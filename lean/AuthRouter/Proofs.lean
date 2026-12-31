import AuthRouter.Machine

namespace AuthRouter

structure Serves (w : World) (now : Int) (req : Req) (c : Cand) : Prop where
  asked : c.route ∈ req.routes
  notExcluded : excluded req c.route = false
  stored : c.cred ∈ w.pool
  provider : c.cred.provider = c.route.provider
  admitted : admits w req.only c.cred = true
  unstopped : googleLogin c.cred = true → stopFor w now req = none
  ready : loginState w now c.route.model c.cred = .ready
  turn : inTurn w now req c = true

theorem ready_usable {w now model c} (h : loginState w now model c = .ready) :
    c.signed = true ∧ c.id ∉ w.refused ∧ lacks w c model = false ∧
      ¬ holdEnd w.holds c.id model now > now := by
  unfold loginState at h
  repeat' split at h
  all_goals simp_all

theorem picks_serves {w now req c} (h : c ∈ picks w now req) : Serves w now req c := by
  obtain ⟨h, turn⟩ := List.mem_filter.mp h
  simp only [readyCands, List.mem_filter, beq_iff_eq] at h
  obtain ⟨h, ready⟩ := h
  simp only [cands, openRoutes, List.mem_flatMap, List.mem_filter, Bool.not_eq_true'] at h
  obtain ⟨r, ⟨asked, open_⟩, h, notShut⟩ := h
  simp only [routeCands, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨x, ⟨mem, ⟨prov, _⟩, adm⟩, rfl⟩ := h
  refine ⟨asked, open_, List.fst_mem_of_mem_zipIdx mem, prov, adm, fun login => ?_, ready, turn⟩
  have login : googleLogin x.1 = true := login
  simpa [shut, login] using notShut

theorem serves_readyCands {w now req c} (h : Serves w now req c) :
    ∃ pos, (⟨c.route, c.cred, pos⟩ : Cand) ∈ readyCands w now req := by
  obtain ⟨pos, at_⟩ := List.mem_iff_getElem?.mp h.stored
  refine ⟨pos, ?_⟩
  have usable_ : usable w c.cred = true := by
    have := ready_usable h.ready
    simp [usable, this.1, this.2.1]
  have open_ : c.route ∈ openRoutes req := by
    simp [openRoutes, h.asked, h.notExcluded]
  have notShut : shut w now req c.cred = false := by
    by_cases login : googleLogin c.cred = true
    · simp [shut, h.unstopped login]
    · simp [shut, login]
  simp only [readyCands, List.mem_filter, beq_iff_eq]
  refine ⟨?_, h.ready⟩
  simp only [cands, List.mem_flatMap, List.mem_filter, Bool.not_eq_true']
  refine ⟨c.route, open_, ?_, notShut⟩
  simp only [routeCands, List.mem_map, List.mem_filter]
  refine ⟨(c.cred, pos), ⟨List.mem_zipIdx_iff_getElem?.mpr at_, ?_⟩, rfl⟩
  simp [h.provider, usable_, h.admitted]

theorem foldl_mem (req : Req) : ∀ (xs : List Cand) (m : Cand),
    xs.foldl (fun m y => if before req y m then y else m) m ∈ m :: xs := by
  intro xs
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro m
    simp only [List.foldl_cons]
    have := ih (if before req y m then y else m)
    split at this <;> simp_all <;> grind

theorem foldl_least (req : Req) : ∀ (xs : List Cand) (m d : Cand), d ∈ m :: xs →
    before req d (xs.foldl (fun m y => if before req y m then y else m) m) = false := by
  intro xs
  induction xs with
  | nil =>
    intro m d h
    simp at h
    simp [h, before]
  | cons y ys ih =>
    intro m d h
    simp only [List.foldl_cons]
    have least := ih (if before req y m then y else m)
    have head := least _ List.mem_cons_self
    by_cases better : before req y m = true
    · simp only [better, ↓reduceIte] at least head ⊢
      rcases List.mem_cons.mp h with rfl | h
      · generalize ys.foldl _ y = r at head ⊢
        simp only [before, decide_eq_true_eq, decide_eq_false_iff_not] at better head ⊢
        omega
      · exact least d h
    · simp only [better, Bool.false_eq_true, ↓reduceIte] at least head ⊢
      rcases List.mem_cons.mp h with rfl | h
      · exact head
      · rcases List.mem_cons.mp h with rfl | h
        · generalize ys.foldl _ m = r at head ⊢
          simp only [before, decide_eq_true_eq, decide_eq_false_iff_not] at better head ⊢
          omega
        · exact least d (List.mem_cons_of_mem _ h)

theorem best_mem {req l c} (h : best req l = some c) : c ∈ l := by
  cases l with
  | nil => simp [best] at h
  | cons x xs =>
    simp only [best, Option.some.injEq] at h
    exact h ▸ foldl_mem req xs x

theorem best_least {req l c} (h : best req l = some c) : ∀ d ∈ l, before req d c = false := by
  cases l with
  | nil => simp
  | cons x xs =>
    simp only [best, Option.some.injEq] at h
    exact fun d mem => h ▸ foldl_least req xs x d mem

theorem serves_picks {w now req c} (h : Serves w now req c) :
    ∃ pos, (⟨c.route, c.cred, pos⟩ : Cand) ∈ picks w now req := by
  obtain ⟨pos, mem⟩ := serves_readyCands h
  exact ⟨pos, List.mem_filter.mpr ⟨mem, h.turn⟩⟩

theorem stopped_not_give {now s c f p n} : stopped now s ≠ .give c f p n := by
  unfold stopped
  split <;> simp

theorem refusal_not_give {w now req c f p n} : refusal w now req ≠ .give c f p n := by
  unfold refusal
  split
  · simp
  split
  · exact stopped_not_give
  · split <;> simp

theorem choose_give {w now req c f p n} (h : choose w now req = .give c f p n) :
    best req (picks w now req) = some c := by
  unfold choose at h
  split at h
  · rename_i d found
    simp only [Answer.give.injEq] at h
    rw [found, h.1]
  · split at h
    · simp at h
    · exact absurd h refusal_not_give

theorem choose_serves {w now req c f p n} (h : choose w now req = .give c f p n) :
    Serves w now req c :=
  picks_serves (best_mem (choose_give h))

theorem choose_first {w now req c f p n} (h : choose w now req = .give c f p n) :
    ∀ d ∈ picks w now req, before req d c = false :=
  best_least (choose_give h)

theorem serves_gives {w now req c} (h : Serves w now req c) :
    ∃ d f p n, choose w now req = .give d f p n := by
  obtain ⟨pos, mem⟩ := serves_picks h
  unfold choose
  split
  · exact ⟨_, _, _, _, rfl⟩
  · rename_i none_
    cases list : picks w now req with
    | nil => simp [list] at mem
    | cons x xs => simp [list, best] at none_

def Spent (w : World) (now : Int) (req : Req) (id : String) : Prop :=
  waiting (choose w now { req with only := id }) = true ∧ disabledEnd w.holds id now ≤ now

def Passed (w : World) (now : Int) (req : Req) (id : String) : Prop :=
  Spent w now req id ∨ (id ∈ w.refused ∧ googleId id = false)

theorem sooner_waiting {held : Option Answer} {next} (kept : ∀ a, held = some a → waiting a = true)
    (more : waiting next = true) : waiting (sooner held next) = true := by
  unfold sooner
  split
  · split
    · exact more
    · exact kept _ rfl
  · exact more

theorem walk_give {w now req c f p n} : ∀ (ids : List String) (rank : Nat) (held : Option Answer),
    (∀ a, held = some a → waiting a = true) → walk w now req ids rank held = .give c f p n →
    ∃ pre id post, ids = pre ++ id :: post ∧
      (∃ f' p' n', choose w now { req with only := id } = .give c f' p' n') ∧
      ∀ j ∈ pre, Passed w now req j := by
  intro ids
  induction ids with
  | nil =>
    intro rank held kept h
    cases held with
    | none => simp [walk] at h
    | some a =>
      simp only [walk, Option.getD_some] at h
      have := kept a rfl
      simp [h, waiting] at this
  | cons id rest ih =>
    intro rank held kept h
    have later : ∀ rank held, (∀ a, held = some a → waiting a = true) → Passed w now req id →
        walk w now req rest rank held = .give c f p n →
        ∃ pre id' post, id :: rest = pre ++ id' :: post ∧
          (∃ f' p' n', choose w now { req with only := id' } = .give c f' p' n') ∧
          ∀ j ∈ pre, Passed w now req j := by
      intro rank held kept passed h
      obtain ⟨pre, id', post, eq, give, before_⟩ := ih _ _ kept h
      refine ⟨id :: pre, id', post, by simp [eq], give, fun j mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact passed
      · exact before_ j mem
    unfold walk at h
    split at h
    · rename_i d f' p' n' found
      simp only [asFallback, Answer.give.injEq] at h
      exact ⟨[], id, rest, rfl, ⟨f', p', n', h.1 ▸ found⟩, by simp⟩
    · simp at h
    · simp at h
    · rename_i notGive _ _
      split at h
      · simp at h
      · rename_i notOff
        split at h
        · rename_i found
          exact later _ _ (fun a eq => Option.some.inj eq ▸ sooner_waiting kept found)
            (.inl ⟨found, by omega⟩) h
        · split at h
          · rename_i passes
            simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at passes
            exact later _ _ kept (.inr passes) h
          · exact absurd h (notGive _ _ _ _)

theorem first_in_order_wins {w now req id rest rank held c f p n}
    (h : choose w now { req with only := id } = .give c f p n) :
    walk w now req (id :: rest) rank held = .give c (f || decide (rank > 0)) p n := by
  simp [walk, h, asFallback]

theorem walk_moves_on_when_spent {w now req id rest rank held}
    (limited : waiting (choose w now { req with only := id }) = true)
    (notDisabled : disabledEnd w.holds id now ≤ now) :
    walk w now req (id :: rest) rank held =
      walk w now req rest (rank + 1) (some (sooner held (choose w now { req with only := id }))) := by
  have : ¬ disabledEnd w.holds id now > now := by omega
  cases answer_ : choose w now { req with only := id } <;> simp [answer_, waiting] at limited <;>
    simp [walk, answer_, this, waiting]

theorem walk_stops_at_disabled {w now req id rest rank held}
    (limited : waiting (choose w now { req with only := id }) = true)
    (disabled : disabledEnd w.holds id now > now) :
    walk w now req (id :: rest) rank held =
      .disabled id (disabledEnd w.holds id now - now) (primaryOf (choose w now { req with only := id })) := by
  cases answer_ : choose w now { req with only := id } <;> simp [answer_, waiting] at limited <;>
    simp [walk, answer_, disabled]

theorem walk_moves_past_a_refused_login {w now req id rest rank held}
    (nothing : choose w now { req with only := id } = .nothing) (refused : id ∈ w.refused)
    (other : googleId id = false) (notDisabled : disabledEnd w.holds id now ≤ now) :
    walk w now req (id :: rest) rank held = walk w now req rest (rank + 1) held := by
  have : ¬ disabledEnd w.holds id now > now := by omega
  simp [walk, nothing, this, refused, other, waiting]

theorem ordered_moves_on_only_when_spent_or_refused {w now req c f p n}
    (isList : ordered req.only = true) (h : answer w now req = .give c f p n) :
    ∃ pre id post, order req.only = pre ++ id :: post ∧
      Serves w now { req with only := id } c ∧ ∀ j ∈ pre, Passed w now req j := by
  unfold answer at h
  split at h
  · simp at h
  simp only [isList, ↓reduceIte] at h
  obtain ⟨pre, id, post, eq, ⟨_, _, _, give⟩, spent⟩ := walk_give _ _ _ (by simp) h
  exact ⟨pre, id, post, eq, choose_serves give, spent⟩

theorem answer_serves {w now req c f p n} (h : answer w now req = .give c f p n) :
    ∃ only, Serves w now { req with only } c ∧
      (if ordered req.only then only ∈ order req.only else only = req.only) := by
  by_cases isList : ordered req.only = true
  · obtain ⟨pre, id, post, eq, serves, _⟩ := ordered_moves_on_only_when_spent_or_refused isList h
    exact ⟨id, serves, by simp [isList, eq]⟩
  · unfold answer at h
    split at h
    · simp at h
    simp only [isList, Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨req.only, choose_serves h, by simp [isList]⟩

theorem foldl_max_ge (p : Hold → Bool) : ∀ (l : List Hold) (m : Int),
    m ≤ l.foldl (fun m h => if p h then max m h.ends else m) m ∧
    ∀ h ∈ l, p h = true → h.ends ≤ l.foldl (fun m h => if p h then max m h.ends else m) m := by
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro m
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨low, each⟩ := ih (if p x then max m x.ends else m)
    refine ⟨?_, fun px => ?_, each⟩
    · by_cases px : p x = true <;> simp only [px, Bool.false_eq_true, ↓reduceIte] at low ⊢ <;> omega
    · simp only [px, ↓reduceIte] at low ⊢
      omega

theorem serves_not_held {w now req c} (serves : Serves w now req c) :
    ∀ h ∈ w.holds, h.id = c.cred.id → (h.model = "" ∨ h.model = c.route.model) → h.ends ≤ now := by
  intro h mem id model
  refine Int.not_lt.mp fun later => (ready_usable serves.ready).2.2.2 ?_
  have applies_ : applies c.cred.id c.route.model h = true := by
    simp [applies, id, model]
  have := (foldl_max_ge (fun h => applies c.cred.id c.route.model h && decide (h.ends > now)) w.holds 0).2
    h mem (by simp [applies_, later])
  exact Int.lt_of_lt_of_le later this

theorem serves_not_refused {w now req c} (serves : Serves w now req c) :
    c.cred.id ∉ w.refused ∧ c.cred.signed = true ∧ lacks w c.cred c.route.model = false :=
  have := ready_usable serves.ready
  ⟨this.2.1, this.1, this.2.2.1⟩

theorem serves_past_a_stop {w now req c s} (serves : Serves w now req c)
    (stop : stopFor w now req = some s) : googleLogin c.cred = false := by
  refine Bool.eq_false_iff.mpr fun login => ?_
  simp [serves.unstopped login] at stop

theorem serves_only {w now req c} (serves : Serves w now req c) (some_ : req.only ≠ "")
    (same : ∃ x ∈ w.pool, x.id = req.only ∧ x.provider = c.cred.provider) : c.cred.id = req.only := by
  have admitted := serves.admitted
  have named : (w.pool.any fun x => x.id == req.only && x.provider == c.cred.provider) = true := by
    simpa using same
  simpa [admits, some_, named] using admitted

theorem unmatched_only_is_an_error {w now req id} (asked : id ∈ wanted req.only)
    (unknown : names w req id = false) : ∃ name kind, answer w now req = .unknownOnly name kind := by
  have found : ∃ name, unmatched w req = some name := by
    unfold unmatched
    split
    · exact ⟨_, rfl⟩
    · cases first : (wanted req.only).find? fun id => !names w req id with
      | none => exact absurd (List.find?_eq_none.mp first id asked) (by simp [unknown])
      | some name => exact ⟨name, rfl⟩
  obtain ⟨name, found⟩ := found
  exact ⟨name, _, by simp only [answer, found]; rfl⟩

theorem given_only_is_matched {w now req c f p n} (h : answer w now req = .give c f p n)
    (some_ : req.only ≠ "") : wanted req.only ≠ [] ∧ ∀ id ∈ wanted req.only, names w req id = true := by
  have matched : unmatched w req = none := by
    unfold answer at h
    split at h
    · simp at h
    · assumption
  unfold unmatched at matched
  split at matched
  · simp at matched
  · rename_i notEmpty
    refine ⟨by simpa [some_] using notEmpty, fun id mem => ?_⟩
    simpa using List.find?_eq_none.mp matched id mem

theorem one_provider_only_never_gives_another_login {w now req c f p n} {provider : String}
    (token : req.chain = false) (one : ∀ r ∈ req.routes, r.provider = provider) (some_ : req.only ≠ "")
    (h : answer w now req = .give c f p n) : c.cred.id ∈ wanted req.only := by
  obtain ⟨only, serves, eq⟩ := answer_serves h
  have mem : only ∈ wanted req.only ∧ only ≠ "" := by
    unfold wanted
    by_cases isList : ordered req.only = true
    · simp only [isList, ↓reduceIte] at eq
      refine ⟨by simpa [some_, isList] using eq, ?_⟩
      simpa [order] using (List.mem_filter.mp eq).2
    · simp only [isList, Bool.false_eq_true, ↓reduceIte] at eq
      subst eq
      exact ⟨by simp [some_, isList], some_⟩
  have named := (given_only_is_matched h some_).2 only mem.1
  simp only [names, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, token, Bool.false_or] at named
  obtain ⟨x, inPool, ⟨sameId, _⟩, head⟩ := named
  have same : x.provider = c.cred.provider := by
    cases routes : req.routes with
    | nil => simp [routes] at head
    | cons r rest =>
      simp only [routes, List.head?_cons, Option.any_some, beq_iff_eq] at head
      rw [← head, one r (by simp [routes]), serves.provider]
      exact (one c.route serves.asked).symm
  have := serves_only serves mem.2 ⟨x, inPool, sameId, same⟩
  exact this.symm ▸ mem.1

theorem settle_world (look now fresh s a) : (settle look now fresh s a).1.toWorld = s.toWorld := by
  unfold settle
  repeat' split
  all_goals rfl

theorem settleAll_world (now fresh) : ∀ (asks : List Ask) (s : State),
    (settleAll now fresh s asks).1.toWorld = s.toWorld := by
  intro asks
  induction asks with
  | nil => simp [settleAll]
  | cons a rest ih =>
    intro s
    simp only [settleAll]
    rw [ih, settle_world]

theorem settle_reply {look now fresh s a t ans}
    (h : Output.reply t ans ∈ (settle look now fresh s a).2) :
    t = a.tag ∧ ans = answer s.toWorld look a.req := by
  unfold settle at h
  repeat' split at h
  all_goals simp_all

theorem settleAll_reply {now fresh t ans} : ∀ (asks : List Ask) (s : State),
    Output.reply t ans ∈ (settleAll now fresh s asks).2 →
    ∃ a ∈ asks, t = a.tag ∧ ans = answer s.toWorld now a.req := by
  intro asks
  induction asks with
  | nil => simp [settleAll]
  | cons a rest ih =>
    intro s h
    simp only [settleAll, List.mem_append] at h
    rcases h with h | h
    · exact ⟨a, List.mem_cons_self, settle_reply h⟩
    · obtain ⟨b, mem, tag, eq⟩ := ih _ h
      exact ⟨b, List.mem_cons_of_mem _ mem, tag, by rw [eq, settle_world]⟩

theorem renewEarly_keeps (s : State) (now : Int) (id : String) :
    (renewEarly s now id).1.toWorld = s.toWorld ∧ (renewEarly s now id).1.pending = s.pending := by
  unfold renewEarly
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem renewEarly_never_replies {s : State} {now id t ans} : Output.reply t ans ∉ (renewEarly s now id).2 := by
  unfold renewEarly
  repeat' split
  all_goals simp

def lookTime : Event → Int → Int
  | .call who (.ask _ _ at_), now => lookAt who at_ now
  | _, now => now

theorem step_reply {s now e t ans} (h : Output.reply t ans ∈ (step s now e).2) :
    ∃ req, ans = answer (step s now e).1.toWorld (lookTime e now) req := by
  cases e with
  | call who cmd =>
    by_cases ok : allowed who cmd = true
    · simp only [step, ok, ↓reduceIte] at h ⊢
      cases cmd with
      | ask tag req at_ =>
        simp only [run1, lookTime] at h ⊢
        exact ⟨req, by rw [settle_world]; exact (settle_reply h).2⟩
      | _ =>
        all_goals
          simp only [run1] at h
          try split at h
          all_goals simp at h
    · simp [step, ok] at h
  | renewed id gen result =>
    by_cases known : s.renewing.contains (id, gen) = true
    · simp only [step, known, ↓reduceIte, finish, lookTime] at h ⊢
      by_cases google : (result == .refused && googleId id) = true
      · simp only [google, ↓reduceIte] at h
        split at h <;> simp at h
      simp only [google, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases cur : current s id gen = true
      · simp only [cur, ↓reduceIte] at h ⊢
        cases result with
        | renewed staleAt =>
          obtain ⟨a, _, _, eq⟩ := settleAll_reply _ _ h
          exact ⟨a.req, by rw [settleAll_world]; exact eq⟩
        | refused =>
          simp only [List.mem_cons, reduceCtorEq, false_or] at h
          obtain ⟨a, _, _, eq⟩ := settleAll_reply _ _ h
          exact ⟨a.req, by simp only [settleAll_world]; exact eq⟩
        | failed => simp at h
      · simp only [cur, Bool.false_eq_true, ↓reduceIte] at h ⊢
        obtain ⟨a, _, _, eq⟩ := settleAll_reply _ _ h
        exact ⟨a.req, by rw [settleAll_world]; exact eq⟩
    · have unknown : (id, gen) ∉ s.renewing := by simpa using known
      simp [step, unknown] at h
  | early id => exact absurd h renewEarly_never_replies

theorem every_login_handed_out_is_ready {s now e t c f p n}
    (h : Output.reply t (.give c f p n) ∈ (step s now e).2) :
    ∃ req, Serves (step s now e).1.toWorld (lookTime e now) req c := by
  obtain ⟨req, eq⟩ := step_reply h
  obtain ⟨only, serves, _⟩ := answer_serves eq.symm
  exact ⟨_, serves⟩

theorem held_login_never_handed_out {s now e t c f p n}
    (h : Output.reply t (.give c f p n) ∈ (step s now e).2) :
    ∀ hold ∈ (step s now e).1.holds, hold.id = c.cred.id →
      (hold.model = "" ∨ hold.model = c.route.model) → hold.ends ≤ lookTime e now :=
  have ⟨_, serves⟩ := every_login_handed_out_is_ready h
  serves_not_held serves

theorem refused_login_never_handed_out {s now e t c f p n}
    (h : Output.reply t (.give c f p n) ∈ (step s now e).2) :
    c.cred.id ∉ (step s now e).1.refused :=
  have ⟨_, serves⟩ := every_login_handed_out_is_ready h
  (serves_not_refused serves).1

theorem restricted_and_renewals_use_real_time (cmd now id gen result) :
    lookTime (.call .restricted cmd) now = now ∧ lookTime (.renewed id gen result) now = now := by
  cases cmd <;> simp [lookTime, lookAt]

theorem foldl_ends_ge : ∀ (l : List Hold) (m : Int), m ≤ l.foldl (fun m h => max m h.ends) m ∧
    ∀ h ∈ l, h.ends ≤ l.foldl (fun m h => max m h.ends) m := by
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro m
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨low, each⟩ := ih (max m x.ends)
    exact ⟨by omega, by omega, each⟩

theorem sameSlot_iff {a b : Hold} :
    sameSlot a b = true ↔ a.id = b.id ∧ a.model = b.model ∧ (a.kind = .disabled ↔ b.kind = .disabled) := by
  simp only [sameSlot, Bool.and_eq_true, beq_iff_eq, and_assoc]
  rw [Bool.eq_iff_iff (a := a.kind == .disabled)]
  simp only [beq_iff_eq]

theorem record_cases (holds : List Hold) (now : Int) (new : Hold) :
    record holds now new = holds.filter (alive now) ∨
    ∃ added, record holds now new = placed (holds.filter (alive now)) added ∧
      added.id = new.id ∧ added.model = new.model ∧ added.kind = new.kind ∧ new.ends ≤ added.ends ∧
      (new.kind = .stop → ∀ x ∈ holds.filter (alive now), sameSlot x new = true → x.ends ≤ added.ends) := by
  simp only [record]
  split
  · split
    · exact .inl rfl
    · obtain ⟨low, each⟩ := foldl_ends_ge ((holds.filter (alive now)).filter (sameSlot · new)) new.ends
      exact .inr ⟨_, rfl, rfl, rfl, rfl, low, fun _ x mem same => each x (List.mem_filter.mpr ⟨mem, same⟩)⟩
  · rename_i notStop
    split
    · exact .inl rfl
    · exact .inr ⟨new, rfl, rfl, rfl, rfl, Int.le_refl _, fun stop => absurd (by simp [stop]) notStop⟩

theorem sameSlot_added {x added new : Hold} (id : added.id = new.id) (model : added.model = new.model)
    (kind : added.kind = new.kind) : sameSlot x added = sameSlot x new := by
  simp [sameSlot, id, model, kind]

theorem record_keeps_switched_off {holds now new id} (off : ∃ h ∈ holds, h.lasting = true ∧ h.id = id) :
    ∃ h ∈ record holds now new, h.lasting = true ∧ h.id = id := by
  obtain ⟨x, mem, lasting, same⟩ := off
  have live : x ∈ holds.filter (alive now) := by simp [alive, mem, lasting]
  rcases record_cases holds now new with eq | ⟨added, eq, newId, model, kind, _⟩ <;> rw [eq]
  · exact ⟨x, live, lasting, same⟩
  · by_cases slot : sameSlot x added = true
    · have old : x.kind = .disabled ∧ googleId x.id = true := by simpa [Hold.lasting] using lasting
      obtain ⟨ids, _, kinds⟩ := sameSlot_iff.mp slot
      exact ⟨added, List.mem_cons_self, by simp [Hold.lasting, kinds.mp old.1, ← ids, old.2], ids ▸ same⟩
    · exact ⟨x, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨live, by simpa using slot⟩), lasting, same⟩

def Paused (holds : List Hold) (id : String) (ends : Int) : Prop :=
  ∃ h ∈ holds, h.id = id ∧ h.kind = .stop ∧ ends ≤ h.ends

theorem record_keeps_pause {holds now new id ends} (paused : Paused holds id ends) (running : now < ends) :
    Paused (record holds now new) id ends := by
  obtain ⟨x, mem, same, stop, later⟩ := paused
  have live : x ∈ holds.filter (alive now) := by
    have : x.ends > now := by omega
    simp [alive, mem, this]
  by_cases kept : x ∈ record holds now new
  · exact ⟨x, kept, same, stop, later⟩
  rcases record_cases holds now new with eq | ⟨added, eq, newId, model, kind, _, longest⟩
  · exact absurd (eq ▸ live) kept
  have slot : sameSlot x added = true := by
    cases other : sameSlot x added
    · exact absurd (eq ▸ List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨live, by simp [other]⟩)) kept
    · rfl
  obtain ⟨ids, _, kinds⟩ := sameSlot_iff.mp slot
  have notDisabled : new.kind ≠ .disabled := fun disabled => by
    have := kinds.mpr (kind ▸ disabled)
    simp [stop] at this
  have slot' : sameSlot x new = true := sameSlot_added newId model kind ▸ slot
  by_cases isStop : new.kind = .stop
  · have := longest isStop x live slot'
    exact ⟨added, eq ▸ List.mem_cons_self, ids ▸ same, kind ▸ isStop, by omega⟩
  · have wins : (holds.filter (alive now)).any (outranks new) = true := by
      refine List.any_eq_true.mpr ⟨x, live, ?_⟩
      simp [outranks, slot', stop, notDisabled]
    have : record holds now new = holds.filter (alive now) := by
      simp [record, isStop, wins]
    exact absurd (this ▸ live) kept

theorem record_disabled_google_is_lasting {holds now ends id} (isGoogle : googleId id = true) :
    ∃ h ∈ record holds now (holdOf id "" ends .disabled), h.lasting = true ∧ h.id = id := by
  have new : holdOf id "" ends .disabled = ⟨id, "", untilEnabled, .disabled⟩ := by simp [holdOf, isGoogle]
  rw [new]
  simp only [record, show (HoldKind.disabled == HoldKind.stop) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i found
    obtain ⟨x, mem, wins⟩ := List.any_eq_true.mp found
    simp only [outranks, Bool.and_eq_true] at wins
    obtain ⟨same, _, kinds⟩ := sameSlot_iff.mp wins.1
    exact ⟨x, mem, by simp [Hold.lasting, kinds.mpr, same, isGoogle], same⟩
  · exact ⟨_, List.mem_cons_self, by simp [Hold.lasting, isGoogle], rfl⟩

theorem record_pauses_google {holds now ends id} (isGoogle : googleId id = true) :
    (∃ h ∈ record holds now (holdOf id "" ends .stop), h.lasting = true ∧ h.id = id) ∨
    Paused (record holds now (holdOf id "" ends .stop)) id ends := by
  have new : holdOf id "" ends .stop = ⟨id, "", ends, .stop⟩ := by simp [holdOf]
  rw [new]
  simp only [record, beq_self_eq_true, ↓reduceIte]
  split
  · rename_i found
    obtain ⟨x, mem, there⟩ := List.any_eq_true.mp found
    simp only [disabledThere, Bool.and_eq_true, beq_iff_eq] at there
    obtain ⟨⟨kind, same⟩, _⟩ := there
    exact .inl ⟨x, mem, by simp [Hold.lasting, kind, same, isGoogle], same⟩
  · exact .inr ⟨_, List.mem_cons_self, rfl, rfl, (foldl_ends_ge _ _).1⟩

theorem dropHolds_keeps_switched_off {holds now dropped id} (off : ∃ h ∈ holds, h.lasting = true ∧ h.id = id) :
    ∃ h ∈ dropHolds holds now dropped, h.lasting = true ∧ h.id = id := by
  obtain ⟨x, mem, lasting, same⟩ := off
  exact ⟨x, by simp [dropHolds, mem, lasting], lasting, same⟩

theorem forgetAll_keeps (now : Int) (l : List Cred) : ∀ (s : State),
    (∀ id, (∃ h ∈ s.holds, h.lasting = true ∧ h.id = id) →
      ∃ h ∈ (l.foldl (fun t c => forgetId t now c.id) s).holds, h.lasting = true ∧ h.id = id) ∧
    (l.foldl (fun t c => forgetId t now c.id) s).renewing = s.renewing ∧
    (l.foldl (fun t c => forgetId t now c.id) s).pending = s.pending := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro s
    simp only [List.foldl_cons]
    obtain ⟨off, renewing, pending⟩ := ih (forgetId s now x.id)
    exact ⟨fun id h => off id (dropHolds_keeps_switched_off h), renewing, pending⟩

theorem renewal_changes_no_hold (s : State) (now : Int) (id : String) (gen : Nat) (result : Renewal) :
    (step s now (.renewed id gen result)).1.holds = s.holds ∧
    (step s now (.renewed id gen result)).1.missing = s.missing := by
  have world : ∀ (fresh : Option String) (asks : List Ask) (u : State),
      (settleAll now fresh u asks).1.holds = u.holds ∧ (settleAll now fresh u asks).1.missing = u.missing :=
    fun fresh asks u => ⟨congrArg World.holds (settleAll_world now fresh asks u),
      congrArg World.missing (settleAll_world now fresh asks u)⟩
  simp only [step]
  split
  · simp only [finish]
    split
    · exact ⟨rfl, rfl⟩
    split
    · cases result <;> simp [world, closed]
    · simp [world, closed]
  · exact ⟨rfl, rfl⟩

theorem switched_off_stays {s now e id} (off : ∃ h ∈ s.holds, h.lasting = true ∧ h.id = id)
    (notEnable : e ≠ .call .full .enableGoogle) :
    ∃ h ∈ (step s now e).1.holds, h.lasting = true ∧ h.id = id := by
  cases e with
  | call who cmd =>
    by_cases ok : allowed who cmd = true
    · simp only [step, ok, ↓reduceIte]
      cases cmd with
      | ask tag req at_ => simp only [run1]; rw [congrArg World.holds (settle_world _ _ _ _ _)]; exact off
      | enableGoogle => cases who <;> simp [allowed] at ok notEnable
      | limit id model status reset cooldown =>
        simp only [run1]; split
        · exact record_keeps_switched_off off
        · exact off
      | disable id model cooldown =>
        simp only [run1]; split
        · exact record_keeps_switched_off off
        · exact off
      | orgRefused id cooldown =>
        simp only [run1]; split
        · exact record_keeps_switched_off off
        · exact off
      | noModel id model => simp only [run1]; split <;> exact off
      | forget id => exact dropHolds_keeps_switched_off off
      | save c => exact dropHolds_keeps_switched_off off
      | remove name => exact (forgetAll_keeps now _ s).1 _ off
      | reorder names => exact off
      | rotate provider => exact off
    · simp only [step, ok, Bool.false_eq_true, ↓reduceIte]
      exact off
  | renewed login gen result =>
    rw [(renewal_changes_no_hold s now login gen result).1]
    exact off
  | early login =>
    simp only [step]
    rw [congrArg World.holds (renewEarly_keeps s now login).1]
    exact off

theorem switched_off_stays_off {id} : ∀ (events : List (Int × Event)) (s : State),
    (∃ h ∈ s.holds, h.lasting = true ∧ h.id = id) →
    (∀ x ∈ events, x.2 ≠ .call .full .enableGoogle) →
    ∃ h ∈ (run s events).holds, h.lasting = true ∧ h.id = id := by
  intro events
  induction events with
  | nil => exact fun _ off _ => off
  | cons x rest ih =>
    intro s off notEnable
    exact ih _ (switched_off_stays off (notEnable x List.mem_cons_self))
      fun y mem => notEnable y (List.mem_cons_of_mem _ mem)

def Signs (id : String) (e : Event) : Prop :=
  e = .call .full (.forget id) ∨ (∃ c, e = .call .full (.save c) ∧ c.id = id) ∨
    ∃ name, e = .call .full (.remove name)

theorem pause_stays {s now e id ends} (paused : Paused s.holds id ends) (running : now < ends)
    (kept : ¬ Signs id e) : Paused (step s now e).1.holds id ends := by
  have dropped : ∀ other, other ≠ id → Paused (dropHolds s.holds now other) id ends := by
    intro other differs
    obtain ⟨x, mem, same, stop, later⟩ := paused
    have : x.ends > now := by omega
    exact ⟨x, by simp [dropHolds, mem, this, same, Ne.symm differs], same, stop, later⟩
  cases e with
  | call who cmd =>
    by_cases ok : allowed who cmd = true
    · simp only [step, ok, ↓reduceIte]
      cases cmd with
      | ask tag req at_ => simp only [run1]; rw [congrArg World.holds (settle_world _ _ _ _ _)]; exact paused
      | enableGoogle =>
        simp only [run1]
        split
        · exact paused
        · obtain ⟨x, mem, same, stop, later⟩ := paused
          have : x.ends > now := by omega
          refine ⟨x, ?_, same, stop, later⟩
          simp only [enable]
          split
          · exact List.mem_filter.mpr ⟨mem, by simp [Hold.lasting, stop, this]⟩
          · exact mem
      | limit id model status reset cooldown =>
        simp only [run1]; split
        · exact record_keeps_pause paused running
        · exact paused
      | disable id model cooldown =>
        simp only [run1]; split
        · exact record_keeps_pause paused running
        · exact paused
      | orgRefused id cooldown =>
        simp only [run1]; split
        · exact record_keeps_pause paused running
        · exact paused
      | noModel id model => simp only [run1]; split <;> exact paused
      | forget other =>
        cases who
        · exact dropped other fun same => kept (.inl (by rw [same]))
        · simp [allowed] at ok
      | save c =>
        cases who
        · exact dropped c.id fun same => kept (.inr (.inl ⟨c, rfl, same⟩))
        · simp [allowed] at ok
      | remove name =>
        cases who
        · exact absurd (.inr (.inr ⟨name, rfl⟩)) kept
        · simp [allowed] at ok
      | reorder names => exact paused
      | rotate provider => exact paused
    · simp only [step, ok, Bool.false_eq_true, ↓reduceIte]
      exact paused
  | renewed login gen result =>
    rw [(renewal_changes_no_hold s now login gen result).1]
    exact paused
  | early login =>
    simp only [step]
    rw [congrArg World.holds (renewEarly_keeps s now login).1]
    exact paused

theorem pause_lasts_until_it_ends {id ends} : ∀ (events : List (Int × Event)) (s : State),
    Paused s.holds id ends → (∀ x ∈ events, x.1 < ends ∧ ¬ Signs id x.2) → Paused (run s events).holds id ends := by
  intro events
  induction events with
  | nil => exact fun _ paused _ => paused
  | cons x rest ih =>
    intro s paused kept
    have here := kept x List.mem_cons_self
    exact ih _ (pause_stays paused here.1 here.2) fun y mem => kept y (List.mem_cons_of_mem _ mem)

theorem step_keeps_missing {s : State} {now e m} (kept : ¬ Signs m.id e) (mem : m ∈ s.missing) :
    m ∈ (step s now e).1.missing := by
  have dropped : ∀ other, other ≠ m.id → m ∈ (forgetId s now other).missing := by
    intro other differs
    exact List.mem_filter.mpr ⟨mem, by simp [Ne.symm differs]⟩
  cases e with
  | call who cmd =>
    by_cases ok : allowed who cmd = true
    · simp only [step, ok, ↓reduceIte]
      cases cmd with
      | ask tag req at_ => simp only [run1]; rw [congrArg World.missing (settle_world _ _ _ _ _)]; exact mem
      | forget other =>
        cases who
        · exact dropped other fun same => kept (.inl (by rw [same]))
        · simp [allowed] at ok
      | save c =>
        cases who
        · exact dropped c.id fun same => kept (.inr (.inl ⟨c, rfl, same⟩))
        · simp [allowed] at ok
      | remove name =>
        cases who
        · exact absurd (.inr (.inr ⟨name, rfl⟩)) kept
        · simp [allowed] at ok
      | enableGoogle => simp only [run1]; split <;> exact mem
      | noModel id named =>
        simp only [run1]
        split
        · exact mem
        · exact List.mem_cons_of_mem _ mem
      | reorder names => exact mem
      | rotate provider => exact mem
      | _ =>
        all_goals
          simp only [run1]
          split <;> exact mem
    · simp only [step, ok, Bool.false_eq_true, ↓reduceIte]
      exact mem
  | renewed id gen result =>
    rw [(renewal_changes_no_hold s now id gen result).2]
    exact mem
  | early id =>
    simp only [step]
    rw [congrArg World.missing (renewEarly_keeps s now id).1]
    exact mem

theorem enable_google_ends_it (s now)
    (served : ∀ x ∈ s.pool, refusedLogin s.toWorld x = false ∧ signedOut x = false) :
    ∀ h ∈ (step s now (.call .full .enableGoogle)).1.holds, h.lasting = false := by
  have free : waitsFor s = none := by
    simp only [waitsFor, Option.map_eq_none_iff, List.find?_eq_none]
    exact fun x mem => by simp [served x mem]
  simp only [step, allowed, ↓reduceIte, run1, free, enable]
  intro h mem
  split at mem
  · simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at mem
    exact mem.2.1
  · rename_i off
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at off
    exact off h mem

theorem enable_google_waits {s : State} {now named} (waits : waitsFor s = some named) :
    step s now (.call .full .enableGoogle) = (s, [.signInFirst named]) := by
  simp [step, allowed, run1, waits]

theorem enable_google_waits_for_a_login_that_needs_sign_in {s : State} {now x} (mem : x ∈ s.pool)
    (needs : refusedLogin s.toWorld x = true ∨ signedOut x = true) :
    ∃ named, step s now (.call .full .enableGoogle) = (s, [.signInFirst named]) := by
  cases first : waitsFor s with
  | some named => exact ⟨named, enable_google_waits first⟩
  | none =>
    simp only [waitsFor, Option.map_eq_none_iff, List.find?_eq_none] at first
    exact absurd (first x mem) (by rcases needs with needs | needs <;> simp [needs])

theorem google_stop_none {w now models} (h : googleStop w now models = none) :
    switchedOff w = none ∧ w.pool.find? (refusedLogin w) = none ∧ w.pool.find? signedOut = none ∧
      pause w now = none ∧ missingFor w models = none := by
  simpa [googleStop, Option.or_eq_none_iff, and_assoc] using h

theorem nothing_stands_against_a_given_google_login {s now e t c f p n}
    (h : Output.reply t (.give c f p n) ∈ (step s now e).2) (login : googleLogin c.cred = true) :
    let w := (step s now e).1.toWorld
    (∀ x ∈ w.holds, countsForGoogle w x.id = true → x.lasting = false ∧ (x.kind = .stop → x.ends ≤ lookTime e now)) ∧
    (∀ x ∈ w.pool, refusedLogin w x = false ∧ signedOut x = false) ∧
    (c.route.model ≠ "" → ∀ m ∈ w.missing, m.model = c.route.model → countsForGoogle w m.id = false) := by
  intro w
  obtain ⟨req, serves⟩ := every_login_handed_out_is_ready h
  have google : google c.route.provider = true := by
    simp only [googleLogin, Bool.and_eq_true] at login
    exact serves.provider ▸ login.1
  have asked : req.routes.any (AuthRouter.google ·.provider) = true :=
    List.any_eq_true.mpr ⟨c.route, serves.asked, google⟩
  have free := serves.unstopped login
  simp only [stopFor, asked, ↓reduceIte] at free
  obtain ⟨off, refused, out, paused, missing⟩ := google_stop_none free
  refine ⟨fun x mem counts => ⟨?_, fun stop => ?_⟩, fun x mem => ?_, fun some_ m mem same => ?_⟩
  · simp only [switchedOff, Option.map_eq_none_iff, List.find?_eq_none] at off
    have := off x mem
    simpa [w, counts] using this
  · simp only [pause, List.find?_eq_none] at paused
    have := paused x mem
    simp only [stop, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, not_and] at this
    exact Int.not_lt.mp fun later => this later counts
  · exact ⟨by simpa using List.find?_eq_none.mp refused x mem, by simpa using List.find?_eq_none.mp out x mem⟩
  · simp only [missingFor, List.findSome?_eq_none_iff, Option.map_eq_none_iff, List.find?_eq_none] at missing
    have model : c.route.model ∈ (req.routes.filter (AuthRouter.google ·.provider)).map (·.model) :=
      List.mem_map.mpr ⟨c.route, List.mem_filter.mpr ⟨serves.asked, google⟩, rfl⟩
    have := missing _ model m mem
    simpa [w, some_, same] using this

theorem no_google_login_while_switched_off {s now e t c f p n id}
    (off : ∃ h ∈ (step s now e).1.holds, h.lasting = true ∧ h.id = id)
    (counts : countsForGoogle (step s now e).1.toWorld id = true)
    (h : Output.reply t (.give c f p n) ∈ (step s now e).2) : googleLogin c.cred = false := by
  refine Bool.eq_false_iff.mpr fun login => ?_
  obtain ⟨x, mem, lasting, same⟩ := off
  have := (nothing_stands_against_a_given_google_login h login).1 x mem (same ▸ counts)
  simp [this.1] at lasting

theorem no_google_login_during_a_pause {s now e t c f p n id ends}
    (paused : Paused (step s now e).1.holds id ends) (running : lookTime e now < ends)
    (counts : countsForGoogle (step s now e).1.toWorld id = true)
    (h : Output.reply t (.give c f p n) ∈ (step s now e).2) : googleLogin c.cred = false := by
  refine Bool.eq_false_iff.mpr fun login => ?_
  obtain ⟨x, mem, same, stop, later⟩ := paused
  have := ((nothing_stands_against_a_given_google_login h login).1 x mem (same ▸ counts)).2 stop
  omega

theorem google_model_not_found_takes_the_model {s now e t c f p n m}
    (mem : m ∈ (step s now e).1.missing) (some_ : m.model ≠ "")
    (counts : countsForGoogle (step s now e).1.toWorld m.id = true)
    (h : Output.reply t (.give c f p n) ∈ (step s now e).2) (login : googleLogin c.cred = true) :
    c.route.model ≠ m.model := by
  intro same
  have := (nothing_stands_against_a_given_google_login h login).2.2 (same ▸ some_) m mem same.symm
  simp [counts] at this

theorem login_needing_sign_in_stops_google {s now e t c f p n x}
    (mem : x ∈ (step s now e).1.pool)
    (needs : refusedLogin (step s now e).1.toWorld x = true ∨ signedOut x = true)
    (h : Output.reply t (.give c f p n) ∈ (step s now e).2) : googleLogin c.cred = false := by
  refine Bool.eq_false_iff.mpr fun login => ?_
  have := (nothing_stands_against_a_given_google_login h login).2.1 x mem
  rcases needs with needs | needs <;> simp [needs] at this

theorem payment_or_organisation_refusal_pauses_google {s now who id model reset cooldown cmd}
    (report : cmd = .limit id model 402 reset cooldown ∨ cmd = .orgRefused id cooldown)
    (fits : inRange cooldown = true) (isGoogle : googleId (resolve s.pool id) = true) :
    let after := (step s now (.call who cmd)).1.holds
    let ends := if cmd matches .orgRefused .. then now + cooldown else limitEnd now reset cooldown
    (∃ h ∈ after, h.lasting = true ∧ h.id = resolve s.pool id) ∨ Paused after (resolve s.pool id) ends := by
  rcases report with rfl | rfl
  · have ok : allowed who (.limit id model 402 reset cooldown) = true := by cases who <;> rfl
    have same : holdOf (resolve s.pool id) model (limitEnd now reset cooldown) .stop =
        holdOf (resolve s.pool id) "" (limitEnd now reset cooldown) .stop := by simp [holdOf]
    simp only [step, ok, ↓reduceIte, run1, fits, isGoogle, beq_self_eq_true, Bool.or_true, Bool.and_self,
      holding, same]
    exact record_pauses_google isGoogle
  · have ok : allowed who (.orgRefused id cooldown) = true := by cases who <;> rfl
    simp only [step, ok, ↓reduceIte, run1, fits, holding, orgKind, isGoogle]
    exact record_pauses_google isGoogle

theorem disabling_a_google_login_switches_it_off {s now who id model cooldown}
    (fits : inRange cooldown = true) (positive : 0 < cooldown) (isGoogle : googleId (resolve s.pool id) = true) :
    ∃ h ∈ (step s now (.call who (.disable id model cooldown))).1.holds,
      h.lasting = true ∧ h.id = resolve s.pool id := by
  have ok : allowed who (.disable id model cooldown) = true := by cases who <;> rfl
  have same : holdOf (resolve s.pool id) model (now + cooldown) .disabled =
      holdOf (resolve s.pool id) "" (now + cooldown) .disabled := by simp [holdOf, isGoogle]
  simp only [step, ok, ↓reduceIte, run1, fits, positive, decide_true, Bool.and_self, holding, same]
  exact record_disabled_google_is_lasting isGoogle

theorem google_refusal_answers_every_waiter_with_an_error {s now id gen}
    (known : s.renewing.contains (id, gen) = true) (isGoogle : googleId id = true) :
    let outs := (step s now (.renewed id gen .refused)).2
    (∀ a ∈ s.pending, a.waits = id → Output.renewFailed a.tag id ∈ outs) ∧ ∀ t ans, Output.reply t ans ∉ outs := by
  intro outs
  have eq : outs = (if current s id gen then [.signInAgain id] else []) ++
      (waitingOn s id).map fun a => .renewFailed a.tag id := by
    simp [outs, step, finish, isGoogle, show (id, gen) ∈ s.renewing by simpa using known]
  refine ⟨fun a mem waits => ?_, fun t ans => ?_⟩ <;> rw [eq]
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨a, by simp [waitingOn, mem, waits], rfl⟩)
  · split <;> simp

theorem refused_login_is_set_aside {s now id gen}
    (known : s.renewing.contains (id, gen) = true) (cur : current s id gen = true) :
    id ∈ (step s now (.renewed id gen .refused)).1.refused := by
  simp only [step, known, ↓reduceIte, finish, cur]
  split
  · exact List.mem_cons_self
  · simp only [settleAll_world]
    exact List.mem_cons_self

theorem every_google_provider_counts :
    ∀ p ∈ ["antigravity-acp", "google-antigravity", "google-gemini-cli"], google p = true := by
  decide

theorem every_google_login_counts (name : String) :
    ∀ p ∈ ["antigravity-acp", "google-antigravity", "google-gemini-cli"], googleId (p ++ ":" ++ name) = true := by
  intro p mem
  refine List.any_eq_true.mpr ⟨p, mem, ?_⟩
  rw [Bool.or_eq_true]
  refine .inr ?_
  simp

theorem stopped_google_answers_why {w now req s} (stop : stopFor w now req = some s)
    (noKeys : ∀ c ∈ w.pool, google c.provider = true → c.kind ≠ .apiKey)
    (onlyGoogle : ∀ r ∈ openRoutes req, google r.provider = true) (someRoute : openRoutes req ≠ []) :
    choose w now req = stopped now s := by
  have none_ : cands w now req = [] := by
    simp only [cands, List.flatMap_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false]
    intro r asked x mem
    simp only [routeCands, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at mem
    obtain ⟨y, ⟨inside, ⟨provider, _⟩, _⟩, rfl⟩ := mem
    have isGoogle : google y.1.provider = true := provider ▸ onlyGoogle r asked
    have := noKeys y.1 (List.fst_mem_of_mem_zipIdx inside) isGoogle
    simp [shut, googleLogin, isGoogle, this, stop]
  have open_ : (openRoutes req).isEmpty = false := by simp [someRoute]
  simp [choose, picks, offered, readyCands, waits, none_, best, refusal, open_, stop]

theorem needs_sign_in_of_mem {w : World} {x} (mem : x ∈ w.pool)
    (needs : refusedLogin w x = true ∨ signedOut x = true) (now : Int) (models : List String)
    (on : switchedOff w = none) :
    ∃ y ∈ w.pool, (refusedLogin w y = true ∨ signedOut y = true) ∧
      ∃ s, googleStop w now models = some s ∧ stopped now s = .signIn y.id := by
  unfold googleStop
  rw [on]
  cases refused : w.pool.find? (refusedLogin w) with
  | some y =>
    exact ⟨y, List.mem_of_find?_eq_some refused, .inl (List.find?_some refused), ⟨.refused, y.id, 0⟩, rfl, rfl⟩
  | none =>
    cases out : w.pool.find? signedOut with
    | some y =>
      exact ⟨y, List.mem_of_find?_eq_some out, .inr (List.find?_some out), ⟨.signedOut, y.id, 0⟩, rfl, rfl⟩
    | none =>
      rcases needs with needs | needs
      · exact absurd needs (List.find?_eq_none.mp refused x mem)
      · exact absurd needs (List.find?_eq_none.mp out x mem)

theorem sign_in_is_named_whatever_only_says {w now req x}
    (mem : x ∈ w.pool) (needs : refusedLogin w x = true ∨ signedOut x = true) (on : switchedOff w = none)
    (noKeys : ∀ c ∈ w.pool, google c.provider = true → c.kind ≠ .apiKey)
    (onlyGoogle : ∀ r ∈ openRoutes req, google r.provider = true) (someRoute : openRoutes req ≠ [])
    (matched : unmatched w req = none) :
    ∃ y ∈ w.pool, (refusedLogin w y = true ∨ signedOut y = true) ∧ answer w now req = .signIn y.id := by
  have asked : req.routes.any (google ·.provider) = true := by
    obtain ⟨r, mem⟩ := List.exists_mem_of_ne_nil _ someRoute
    exact List.any_eq_true.mpr ⟨r, (List.mem_filter.mp mem).1, onlyGoogle r mem⟩
  obtain ⟨y, inPool, isOut, s, stop, said⟩ :=
    needs_sign_in_of_mem mem needs now ((req.routes.filter (google ·.provider)).map (·.model)) on
  have why : ∀ only, choose w now { req with only } = .signIn y.id := by
    intro only
    have stop : stopFor w now { req with only } = some s := by simpa [stopFor, asked] using stop
    exact said ▸ stopped_google_answers_why stop noKeys onlyGoogle someRoute
  refine ⟨y, inPool, isOut, ?_⟩
  simp only [answer, matched]
  split
  · rename_i isList
    cases list : order req.only with
    | nil =>
      have some_ : req.only ≠ "" := fun empty => by
        rw [empty] at isList
        exact absurd isList (by decide)
      simp [unmatched, wanted, some_, isList, list] at matched
    | cons id rest => simp [walk, why id]
  · exact why req.only

theorem restricted_cannot_administer {s now cmd} (no : allowed .restricted cmd = false) :
    step s now (.call .restricted cmd) = (s, [.denied]) := by
  simp [step, no]

theorem restricted_keeps_logins (s now cmd) :
    (step s now (.call .restricted cmd)).1.pool = s.pool ∧
    (step s now (.call .restricted cmd)).1.refused = s.refused := by
  cases cmd <;> simp only [step, allowed, ↓reduceIte, Bool.false_eq_true, run1, and_self]
  case ask => exact ⟨congrArg World.pool (settle_world ..), congrArg World.refused (settle_world ..)⟩
  all_goals split <;> exact ⟨rfl, rfl⟩

theorem disabled_hold_survives_record {holds now new x} (mem : x ∈ holds)
    (disabled : x.kind = .disabled) (live : x.ends > now) :
    ∃ y ∈ record holds now new, sameSlot y x = true ∧ y.kind = .disabled ∧ x.ends ≤ y.ends := by
  have kept : x ∈ holds.filter (alive now) := by simp [alive, mem, live]
  have self : sameSlot x x = true := by simp [sameSlot]
  by_cases still : x ∈ record holds now new
  · exact ⟨x, still, self, disabled, Int.le_refl _⟩
  rcases record_cases holds now new with eq | ⟨added, eq, newId, model, kind, later, _⟩
  · exact absurd (eq ▸ kept) still
  have slot : sameSlot x added = true := by
    cases other : sameSlot x added
    · exact absurd (eq ▸ List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨kept, by simp [other]⟩)) still
    · rfl
  obtain ⟨ids, models, kinds⟩ := sameSlot_iff.mp slot
  have isDisabled : new.kind = .disabled := kind ▸ kinds.mp disabled
  refine ⟨added, eq ▸ List.mem_cons_self, sameSlot_iff.mpr ⟨ids.symm, models.symm, kinds.symm⟩,
    kinds.mp disabled, ?_⟩
  have slot' : sameSlot x new = true := sameSlot_added newId model kind ▸ slot
  by_cases longer : x.ends > new.ends
  · have wins : (holds.filter (alive now)).any (outranks new) = true :=
      List.any_eq_true.mpr ⟨x, kept, by simp [outranks, slot', isDisabled, longer]⟩
    have : record holds now new = holds.filter (alive now) := by
      simp [record, isDisabled, wins]
    exact absurd (this ▸ kept) still
  · omega

theorem report_is_held (holds now) (new : Hold) (notStop : new.kind ≠ .stop)
    (free : ∀ x ∈ holds, sameSlot x new = true → x.kind ≠ .stop) :
    ∃ y ∈ record holds now new, sameSlot y new = true ∧ new.ends ≤ y.ends := by
  have self : sameSlot new new = true := by simp [sameSlot]
  have : (new.kind == .stop) = false := by simpa using notStop
  simp only [record, this, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i found
    obtain ⟨x, mem, wins⟩ := List.any_eq_true.mp found
    have noPause : (x.kind == .stop) = false ∨ sameSlot x new = false := by
      cases slot : sameSlot x new
      · exact .inr rfl
      · exact .inl (by simpa using free x (List.mem_filter.mp mem).1 slot)
    simp only [outranks, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at wins
    rcases noPause with noPause | noPause
    · rcases wins.2 with paused | longer
      · simp [noPause] at paused
      · exact ⟨x, mem, wins.1, Int.le_of_lt longer.2⟩
    · simp [noPause] at wins
  · exact ⟨new, List.mem_cons_self, self, Int.le_refl _⟩

theorem limit_and_disabled_hold_are_both_kept {holds now new x} (mem : x ∈ holds)
    (disabled : x.kind = .disabled) (live : x.ends > now) (limit : new.kind ≠ .disabled)
    (notStop : new.kind ≠ .stop) (free : ∀ y ∈ holds, sameSlot y new = true → y.kind ≠ .stop) :
    x ∈ record holds now new ∧ ∃ y ∈ record holds now new, sameSlot y new = true ∧ new.ends ≤ y.ends := by
  refine ⟨?_, report_is_held holds now new notStop free⟩
  have kept : x ∈ holds.filter (alive now) := by simp [alive, mem, live]
  rcases record_cases holds now new with eq | ⟨added, eq, newId, model, kind, _⟩ <;> rw [eq]
  · exact kept
  have other : sameSlot x added = false := by
    rw [sameSlot_added newId model kind]
    exact Bool.eq_false_iff.mpr fun slot => limit ((sameSlot_iff.mp slot).2.2.mp disabled)
  exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨kept, by simp [other]⟩)

theorem longer_hold_wins {holds now new x id model} (mem : x ∈ holds)
    (disabled : x.kind = .disabled) (live : x.ends > now) (limit : new.kind ≠ .disabled)
    (notStop : new.kind ≠ .stop) (free : ∀ y ∈ holds, sameSlot y new = true → y.kind ≠ .stop)
    (newLive : new.ends > now) (onOld : applies id model x = true) (onNew : applies id model new = true) :
    x.ends ≤ holdEnd (record holds now new) id model now ∧
    new.ends ≤ holdEnd (record holds now new) id model now := by
  obtain ⟨oldKept, y, yMem, slot, later⟩ :=
    limit_and_disabled_hold_are_both_kept mem disabled live limit notStop free
  have onY : applies id model y = true := by
    obtain ⟨sameId, sameModel, _⟩ := sameSlot_iff.mp slot
    simpa [applies, sameId, sameModel] using onNew
  have yLive : y.ends > now := Int.lt_of_lt_of_le newLive later
  have most := (foldl_max_ge (fun h => applies id model h && decide (h.ends > now)) (record holds now new) 0).2
  exact ⟨most x oldKept (by simp [onOld, live]),
    Int.le_trans later (most y yMem (by simp [onY, yLive]))⟩

theorem usage_limit_while_disabled_is_kept {s now who id model status reset cooldown x}
    (fits : inRange cooldown = true)
    (usage : status = 429 ∨ (status = 402 ∧ googleId (resolve s.pool id) = false))
    (mem : x ∈ s.holds) (disabled : x.kind = .disabled) (live : x.ends > now)
    (free : ∀ h ∈ s.holds, h.id = resolve s.pool id → h.model = model → h.kind ≠ .stop) :
    let after := (step s now (.call who (.limit id model status reset cooldown))).1.holds
    x ∈ after ∧ ∃ y ∈ after, y.id = resolve s.pool id ∧ y.model = model ∧ y.kind ≠ .disabled ∧
      limitEnd now reset cooldown ≤ y.ends := by
  have ok : allowed who (.limit id model status reset cooldown) = true := by cases who <;> rfl
  have counted : (inRange cooldown && (status == 429 || status == 402)) = true := by
    rcases usage with rfl | ⟨rfl, _⟩ <;> simp [fits]
  have noPayment : (status == 402 && googleId (resolve s.pool id)) = false := by
    rcases usage with rfl | ⟨_, other⟩ <;> simp [*]
  have notDisabled : limitKind now reset ≠ .disabled := by
    unfold limitKind
    split <;> simp
  have notStop : limitKind now reset ≠ .stop := by
    unfold limitKind
    split <;> simp
  have new : holdOf (resolve s.pool id) model (limitEnd now reset cooldown) (limitKind now reset) =
      ⟨resolve s.pool id, model, limitEnd now reset cooldown, limitKind now reset⟩ := by
    simp [holdOf, notDisabled, notStop]
  simp only [step, ok, ↓reduceIte, run1, counted, noPayment, Bool.false_eq_true, holding, new]
  obtain ⟨oldKept, y, yMem, slot, later⟩ :=
    limit_and_disabled_hold_are_both_kept
      (new := ⟨resolve s.pool id, model, limitEnd now reset cooldown, limitKind now reset⟩)
      mem disabled live notDisabled notStop fun h mem same =>
        free h mem (sameSlot_iff.mp same).1 (sameSlot_iff.mp same).2.1
  obtain ⟨sameId, sameModel, kinds⟩ := sameSlot_iff.mp slot
  exact ⟨oldKept, y, yMem, sameId, sameModel, fun h => notDisabled (kinds.mp h), later⟩

def Sound (s : State) : Prop :=
  (s.renewing.map (·.1)).Nodup ∧ ∀ a ∈ s.pending, a.waits ∈ s.renewing.map (·.1)

theorem settle_sound {look now fresh s a} (sound : Sound s) : Sound (settle look now fresh s a).1 := by
  unfold settle
  split
  · rename_i c f p n _
    split
    · split
      · rename_i busy
        refine ⟨sound.1, fun b mem => ?_⟩
        rcases List.mem_append.mp mem with mem | mem
        · exact sound.2 b mem
        · simp only [List.mem_singleton] at mem
          obtain ⟨x, inside, same⟩ := List.any_eq_true.mp busy
          subst mem
          exact List.mem_map.mpr ⟨x, inside, by simpa using same⟩
      · rename_i idle
        refine ⟨?_, fun b mem => ?_⟩
        · simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun inside => idle ?_, sound.1⟩
          obtain ⟨x, inside, same⟩ := List.mem_map.mp inside
          exact List.any_eq_true.mpr ⟨x, inside, by simpa using same⟩
        · simp only [List.map_cons, List.mem_cons]
          rcases List.mem_append.mp mem with mem | mem
          · exact .inr (sound.2 b mem)
          · simp only [List.mem_singleton] at mem
            exact .inl (by rw [mem])
    · exact sound
  · exact sound

theorem settleAll_sound {now fresh} : ∀ (asks : List Ask) (s : State), Sound s →
    Sound (settleAll now fresh s asks).1 := by
  intro asks
  induction asks with
  | nil => exact fun _ sound => sound
  | cons a rest ih => exact fun s sound => ih _ (settle_sound sound)

theorem closed_sound {s id} (sound : Sound s) : Sound (closed s id) := by
  refine ⟨sound.1.sublist (List.filter_sublist.map _), fun a mem => ?_⟩
  simp only [closed, List.mem_filter, bne_iff_ne] at mem
  obtain ⟨x, inside, same⟩ := List.mem_map.mp (sound.2 a mem.1)
  exact List.mem_map.mpr ⟨x, by simp [closed, inside, same, mem.2], same⟩

theorem renewEarly_sound {s : State} {now id} (sound : Sound s) : Sound (renewEarly s now id).1 := by
  unfold renewEarly
  split
  · split
    · exact sound
    · rename_i idle
      simp only [Bool.or_eq_true, not_or] at idle
      refine ⟨?_, fun b mem => ?_⟩
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun inside => idle.1.1 ?_, sound.1⟩
        obtain ⟨x, inside, same⟩ := List.mem_map.mp inside
        exact List.any_eq_true.mpr ⟨x, inside, by simpa using same⟩
      · simp only [List.map_cons, List.mem_cons]
        exact .inr (sound.2 b mem)
  · exact sound

theorem step_sound {s now e} (sound : Sound s) : Sound (step s now e).1 := by
  cases e with
  | call who cmd =>
    by_cases ok : allowed who cmd = true
    · simp only [step, ok, ↓reduceIte]
      cases cmd with
      | ask tag req at_ => exact settle_sound sound
      | remove name =>
        have keeps := forgetAll_keeps now (s.pool.filter (named s.pool name)) s
        unfold Sound run1
        simp only [keeps.2.1, keeps.2.2]
        exact sound
      | _ =>
        all_goals
          simp only [run1]
          try split
          all_goals exact sound
    · simp only [step, ok, Bool.false_eq_true, ↓reduceIte]
      exact sound
  | renewed id gen result =>
    by_cases known : s.renewing.contains (id, gen) = true
    · have kept : Sound (closed s id) := closed_sound sound
      simp only [step, known, ↓reduceIte, finish]
      split
      · exact kept
      split
      · cases result with
        | renewed staleAt => exact settleAll_sound _ _ kept
        | refused => exact settleAll_sound _ _ kept
        | failed => exact kept
      · exact settleAll_sound _ _ kept
    · simp only [step, known, Bool.false_eq_true, ↓reduceIte]
      exact sound
  | early id => exact renewEarly_sound sound

theorem never_two_renewals_and_no_orphans : ∀ (events : List (Int × Event)) (s : State),
    Sound s → Sound (run s events) := by
  intro events
  induction events with
  | nil => exact fun _ sound => sound
  | cons x rest ih => exact fun s sound => ih _ (step_sound sound)

theorem start_sound : Sound {} := by
  simp [Sound]

theorem settle_pending (look now fresh s a) :
    ∀ b ∈ s.pending, b ∈ (settle look now fresh s a).1.pending := by
  intro b mem
  unfold settle
  repeat' split
  all_goals simp [mem]

theorem settleAll_pending (now fresh) : ∀ (asks : List Ask) (s : State),
    ∀ b ∈ s.pending, b ∈ (settleAll now fresh s asks).1.pending := by
  intro asks
  induction asks with
  | nil => exact fun _ _ mem => mem
  | cons a rest ih => exact fun s b mem => ih _ b (settle_pending _ _ _ _ _ b mem)

theorem settle_fate (look now fresh s a) :
    Output.reply a.tag (answer s.toWorld look a.req) ∈ (settle look now fresh s a).2 ∨
    ∃ c f p n, answer s.toWorld look a.req = .give c f p n ∧
      { a with waits := c.cred.id } ∈ (settle look now fresh s a).1.pending := by
  unfold settle
  split
  · rename_i c f p n found
    split
    · refine .inr ⟨c, f, p, n, found, ?_⟩
      split <;> simp
    · exact .inl (by simp [found])
  · exact .inl (by simp)

theorem settleAll_fate (now fresh) : ∀ (asks : List Ask) (s : State), ∀ a ∈ asks,
    Output.reply a.tag (answer s.toWorld now a.req) ∈ (settleAll now fresh s asks).2 ∨
    ∃ c f p n, answer s.toWorld now a.req = .give c f p n ∧
      { a with waits := c.cred.id } ∈ (settleAll now fresh s asks).1.pending := by
  intro asks
  induction asks with
  | nil => simp
  | cons x rest ih =>
    intro s a mem
    simp only [settleAll, List.mem_append]
    rcases List.mem_cons.mp mem with rfl | mem
    · rcases settle_fate now now fresh s a with reply | ⟨c, f, p, n, give, queued⟩
      · exact .inl (.inl reply)
      · exact .inr ⟨c, f, p, n, give, settleAll_pending _ _ _ _ _ queued⟩
    · rcases ih (settle now now fresh s x).1 a mem with reply | ⟨c, f, p, n, give, queued⟩
      · rw [settle_world] at reply
        exact .inl (.inr reply)
      · rw [settle_world] at give
        exact .inr ⟨c, f, p, n, give, queued⟩

theorem renewal_answers_every_waiter {s now id gen result a}
    (known : s.renewing.contains (id, gen) = true) (mem : a ∈ s.pending) (waits : a.waits = id) :
    (∃ ans, Output.reply a.tag ans ∈ (step s now (.renewed id gen result)).2) ∨
    (∃ next, { a with waits := next } ∈ (step s now (.renewed id gen result)).1.pending) ∨
    Output.renewFailed a.tag id ∈ (step s now (.renewed id gen result)).2 := by
  have waiting : a ∈ waitingOn s id := by simp [waitingOn, mem, waits]
  have fates : ∀ fresh t,
      (∃ ans, Output.reply a.tag ans ∈ (settleAll now fresh t (waitingOn s id)).2) ∨
      ∃ next, { a with waits := next } ∈ (settleAll now fresh t (waitingOn s id)).1.pending := by
    intro fresh t
    rcases settleAll_fate now fresh _ t a waiting with reply | ⟨c, _, _, _, _, queued⟩
    · exact .inl ⟨_, reply⟩
    · exact .inr ⟨c.cred.id, queued⟩
  simp only [step, known, ↓reduceIte, finish]
  generalize closed s id = u
  split
  · exact .inr (.inr (List.mem_append_right _ (List.mem_map.mpr ⟨a, waiting, rfl⟩)))
  split
  · cases result with
    | renewed staleAt =>
      rcases fates (some id) { u with pool := restale id staleAt u.pool } with h | h
      · exact .inl h
      · exact .inr (.inl h)
    | refused =>
      rcases fates none { u with refused := id :: u.refused } with ⟨ans, h⟩ | h
      · exact .inl ⟨ans, List.mem_cons_of_mem _ h⟩
      · exact .inr (.inl h)
    | failed => exact .inr (.inr (List.mem_map.mpr ⟨a, waiting, rfl⟩))
  · rcases fates none u with h | h
    · exact .inl h
    · exact .inr (.inl h)

def refuse (s : State) (id : String) : World := { s.toWorld with refused := id :: s.refused }

theorem invalid_grant_falls_through {s now id gen a c}
    (known : s.renewing.contains (id, gen) = true) (cur : current s id gen = true)
    (mem : a ∈ s.pending) (waits : a.waits = id) (single : ordered a.req.only = false)
    (matched : unmatched s.toWorld a.req = none)
    (notGoogle : googleId id = false) (other : Serves (refuse s id) now a.req c) :
    let after := step s now (.renewed id gen .refused)
    id ∈ after.1.refused ∧
    ∃ d f p n, d.cred.id ≠ id ∧
      (Output.reply a.tag (.give d f p n) ∈ after.2 ∨ { a with waits := d.cred.id } ∈ after.1.pending) := by
  intro after
  have waiting : a ∈ waitingOn s id := by simp [waitingOn, mem, waits]
  have eq : after =
      ((settleAll now none { closed s id with refused := id :: s.refused } (waitingOn s id)).1,
       .signInAgain id ::
        (settleAll now none { closed s id with refused := id :: s.refused } (waitingOn s id)).2) := by
    simp only [after, step, known, ↓reduceIte, finish, cur, notGoogle, Bool.and_false, Bool.false_eq_true]
    rfl
  have world : ({ closed s id with refused := id :: s.refused } : State).toWorld = refuse s id := rfl
  refine ⟨?_, ?_⟩
  · rw [eq]
    simp only [settleAll_world]
    exact List.mem_cons_self
  · obtain ⟨d, f, p, n, give⟩ := serves_gives other
    have given : answer (refuse s id) now a.req = .give d f p n := by
      have same : unmatched (refuse s id) a.req = none := matched
      simp [answer, same, single, give]
    have different : d.cred.id ≠ id := fun same =>
      (serves_not_refused (choose_serves give)).1 (by simp [refuse, same])
    refine ⟨d, f, p, n, different, ?_⟩
    rw [eq]
    rcases settleAll_fate now none _ { closed s id with refused := id :: s.refused } a waiting with
      reply | ⟨c', f', p', n', give', queued⟩
    · rw [world, given] at reply
      exact .inl (List.mem_cons_of_mem _ reply)
    · rw [world, given] at give'
      simp only [Answer.give.injEq] at give'
      exact .inr (give'.1 ▸ queued)

theorem invalid_grant_never_errors_elsewhere {s now id gen t i} (notGoogle : googleId id = false) :
    Output.renewFailed t i ∉ (step s now (.renewed id gen .refused)).2 := by
  have none_ : ∀ (asks : List Ask) (u : State),
      Output.renewFailed t i ∉ (settleAll now none u asks).2 := by
    intro asks
    induction asks with
    | nil => simp [settleAll]
    | cons a rest ih =>
      intro u
      simp only [settleAll, List.mem_append, not_or]
      refine ⟨?_, ih _⟩
      unfold settle
      repeat' split
      all_goals simp
  by_cases known : s.renewing.contains (id, gen) = true
  · simp only [step, known, ↓reduceIte, finish, notGoogle, Bool.and_false, Bool.false_eq_true]
    split
    · simp only [List.mem_cons, reduceCtorEq, false_or]
      exact none_ _ _
    · exact none_ _ _
  · have unknown : (id, gen) ∉ s.renewing := by simpa using known
    simp [step, unknown]

theorem invalid_grant_is_classified (status staleAt) (h : status < 500) :
    classify status "invalid_grant" false staleAt = .refused := by
  simp [classify, h]

theorem google_login_ahead_is_at_its_usage_limit {s now e t c f p n}
    (h : Output.reply t (.give c f p n) ∈ (step s now e).2) (login : googleLogin c.cred = true) :
    let w := (step s now e).1.toWorld
    ∃ req, Serves w (lookTime e now) req c ∧
      ∀ d ∈ listed w req, googleLogin d.cred = true → ahead w req d c.cred.id = true →
        ∃ hold ∈ w.holds, (hold.kind = .cool ∨ hold.kind = .reset) ∧
          applies d.cred.id d.route.model hold = true ∧ lookTime e now < hold.ends := by
  intro w
  obtain ⟨req, serves⟩ := every_login_handed_out_is_ready h
  refine ⟨req, serves, fun d mem other first => ?_⟩
  have turn := serves.turn
  simp only [inTurn, login, Bool.not_true, Bool.false_or, List.all_eq_true] at turn
  have spent : limited w (lookTime e now) d = true := by
    have := turn d mem
    have first : ahead (step s now e).1.toWorld req d c.cred.id = true := first
    simpa only [other, first, Bool.not_true, Bool.false_or] using this
  simp only [limited, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at spent
  obtain ⟨_, hold, held, ⟨usage, onIt⟩, live⟩ := spent
  exact ⟨hold, held, usage, onIt, live⟩

theorem api_keys_and_other_providers_skip_the_google_rules {w now req} {c : Cand} (asked : c.route ∈ req.routes)
    (notExcluded : excluded req c.route = false) (stored : c.cred ∈ w.pool)
    (provider : c.cred.provider = c.route.provider) (admitted : admits w req.only c.cred = true)
    (ready : loginState w now c.route.model c.cred = .ready) (other : googleLogin c.cred = false) :
    ∃ d f p n, choose w now req = .give d f p n :=
  serves_gives (c := c) ⟨asked, notExcluded, stored, provider, admitted,
    fun login => by simp [other] at login, ready, by simp [inTurn, other]⟩

theorem refusal_stays {s : State} {now e id} (refused : id ∈ s.refused)
    (notForgotten : e = .call .full (.forget id) → googleId id = true)
    (notSigned : ∀ c, e = .call .full (.save c) → c.id ≠ id) (notRemoved : ∀ name, e ≠ .call .full (.remove name)) :
    id ∈ (step s now e).1.refused := by
  cases e with
  | call who cmd =>
    by_cases ok : allowed who cmd = true
    · simp only [step, ok, ↓reduceIte]
      cases cmd with
      | ask tag req at_ =>
        simp only [run1]
        rw [settle_world]
        exact refused
      | save c =>
        cases who
        · have other : id ≠ c.id := fun same => notSigned c rfl same.symm
          simp [run1, forgetId, List.mem_filter, refused, other]
        · simp [allowed] at ok
      | remove name => cases who <;> simp [allowed] at ok notRemoved
      | forget login =>
        refine List.mem_filter.mpr ⟨refused, ?_⟩
        by_cases same : id = login
        · cases who
          · simp [notForgotten (by rw [same])]
          · simp [allowed] at ok
        · simp [same]
      | enableGoogle => simp only [run1]; split <;> exact refused
      | reorder names => exact refused
      | rotate provider => exact refused
      | _ =>
        all_goals
          simp only [run1]
          split <;> exact refused
    · simp only [step, ok, Bool.false_eq_true, ↓reduceIte]
      exact refused
  | renewed login gen result =>
    have pool : ∀ (fresh : Option String) (asks : List Ask) (u : State),
        (settleAll now fresh u asks).1.refused = u.refused :=
      fun fresh asks u => congrArg World.refused (settleAll_world now fresh asks u)
    by_cases known : s.renewing.contains (login, gen) = true
    · simp only [step, known, ↓reduceIte, finish]
      split
      · dsimp only
        split
        · exact List.mem_cons_of_mem _ refused
        · exact refused
      split
      · cases result with
        | renewed staleAt => simp only [pool]; exact refused
        | refused => simp only [pool]; exact List.mem_cons_of_mem _ refused
        | failed => exact refused
      · rw [pool]
        exact refused
    · simp only [step, known, Bool.false_eq_true, ↓reduceIte]
      exact refused
  | early login =>
    simp only [step]
    rw [congrArg World.refused (renewEarly_keeps s now login).1]
    exact refused

theorem never_signed_in_means_no_record_and_no_token (m token) :
    signOf m token = .never ↔ m = .unconfirmed ∧ token = .absent := by
  cases m <;> cases token <;> simp [signOf]

theorem signed_in_means_record_and_token (m token) :
    signOf m token = .on ↔ m = .confirmed ∧ token = .present := by
  cases m <;> cases token <;> simp [signOf]

theorem an_unrecorded_token_is_signed_out : signOf .unconfirmed .present = .out := rfl

theorem an_unreadable_marker_is_signed_out (token) : signOf .unreadable token = .out := by
  cases token <;> rfl

theorem signed_out_login_is_never_handed_out {s now e t c f p n}
    (h : Output.reply t (.give c f p n) ∈ (step s now e).2) : c.cred.sign = .on := by
  have ⟨_, serves⟩ := every_login_handed_out_is_ready h
  simpa [Cred.signed] using (serves_not_refused serves).2.1

theorem mem_pickOrder {x : Cred} : ∀ (names : List String) (pool : List Cred), x ∈ pool → x ∈ pickOrder names pool := by
  intro names
  induction names with
  | nil => simp [pickOrder]
  | cons n ns ih =>
    intro pool mem
    simp only [pickOrder]
    split
    · rename_i c _
      by_cases same : x = c
      · exact same ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ ((List.mem_erase_of_ne same).mpr mem))
    · exact ih _ mem

theorem mem_rotate {x : Cred} {pool : List Cred} (provider : String) (mem : x ∈ pool) : x ∈ rotate provider pool := by
  unfold rotate
  split
  · rename_i c _
    by_cases same : x = c
    · exact List.mem_append_right _ (by simp [same])
    · exact List.mem_append_left _ ((List.mem_erase_of_ne same).mpr mem)
  · exact mem

theorem mem_of_pickOrder {x : Cred} : ∀ (names : List String) (pool : List Cred),
    x ∈ pickOrder names pool → x ∈ pool := by
  intro names
  induction names with
  | nil => simp [pickOrder]
  | cons n ns ih =>
    intro pool mem
    simp only [pickOrder] at mem
    split at mem
    · rename_i c found
      rcases List.mem_cons.mp mem with rfl | mem
      · exact List.mem_of_find?_eq_some found
      · exact List.mem_of_mem_erase (ih _ mem)
    · exact ih _ mem

theorem mem_of_rotate {x : Cred} {pool : List Cred} (provider : String) (mem : x ∈ rotate provider pool) :
    x ∈ pool := by
  unfold rotate at mem
  split at mem
  · rename_i c found
    rcases List.mem_append.mp mem with mem | mem
    · exact List.mem_of_mem_erase mem
    · exact List.mem_singleton.mp mem ▸ List.mem_of_find?_eq_some found
  · exact mem

def Held (pool : List Cred) (name : String) (is : Cred → Prop) : Prop := ∃ x ∈ pool, x.name = name ∧ is x

theorem stored_login_stays {s : State} {now e name} {is : Cred → Prop}
    (stale : ∀ c at_, is c → is { c with staleAt := at_ }) (out : Held s.pool name is)
    (notSigned : ∀ c, e = .call .full (.save c) → c.name ≠ name) (notRemoved : e ≠ .call .full (.remove name)) :
    Held (step s now e).1.pool name is := by
  have restaled : ∀ id staleAt, Held (restale id staleAt s.pool) name is := by
    intro id staleAt
    obtain ⟨x, mem, same, holds⟩ := out
    refine ⟨_, List.mem_map.mpr ⟨x, mem, rfl⟩, ?_⟩
    split
    · exact ⟨same, stale _ _ holds⟩
    · exact ⟨same, holds⟩
  cases e with
  | call who cmd =>
    by_cases ok : allowed who cmd = true
    · simp only [step, ok, ↓reduceIte]
      cases cmd with
      | ask tag req at_ =>
        simp only [run1]
        rw [congrArg World.pool (settle_world _ _ _ _ _)]
        exact out
      | save c =>
        cases who
        · have other : c.name ≠ name := notSigned c rfl
          obtain ⟨x, mem, same, holds⟩ := out
          refine ⟨x, ?_, same, holds⟩
          have kept : entry c.name (c.kind == .login) x = false := by
            simp [entry, same, Ne.symm other]
          simp only [run1, upsert]
          split
          · exact List.mem_map.mpr ⟨x, mem, by simp [kept]⟩
          · exact List.mem_append_left _ mem
        · simp [allowed] at ok
      | remove gone =>
        cases who
        · have other : gone ≠ name := fun same => notRemoved (by rw [same])
          obtain ⟨x, mem, same, holds⟩ := out
          refine ⟨x, ?_, same, holds⟩
          simp only [run1]
          refine List.mem_filter.mpr ⟨mem, ?_⟩
          simp [named, entry, same, Ne.symm other]
        · simp [allowed] at ok
      | reorder names =>
        obtain ⟨x, mem, same⟩ := out
        exact ⟨x, mem_pickOrder _ _ mem, same⟩
      | rotate provider =>
        obtain ⟨x, mem, same⟩ := out
        exact ⟨x, mem_rotate _ mem, same⟩
      | forget login => exact out
      | enableGoogle => simp only [run1]; split <;> exact out
      | _ =>
        all_goals
          simp only [run1]
          split <;> exact out
    · simp only [step, ok, Bool.false_eq_true, ↓reduceIte]
      exact out
  | renewed login gen result =>
    have pool : ∀ (fresh : Option String) (asks : List Ask) (u : State),
        (settleAll now fresh u asks).1.pool = u.pool :=
      fun fresh asks u => congrArg World.pool (settleAll_world now fresh asks u)
    by_cases known : s.renewing.contains (login, gen) = true
    · simp only [step, known, ↓reduceIte, finish]
      split
      · exact out
      split
      · cases result with
        | renewed staleAt => simp only [pool]; exact restaled _ _
        | refused => simp only [pool]; exact out
        | failed => exact out
      · rw [pool]
        exact out
    · simp only [step, known, Bool.false_eq_true, ↓reduceIte]
      exact out
  | early login =>
    simp only [step]
    rw [congrArg World.pool (renewEarly_keeps s now login).1]
    exact out

theorem stored_after {s : State} {now e x} (mem : x ∈ (step s now e).1.pool) :
    (∃ y ∈ s.pool, y.id = x.id ∧ y.provider = x.provider ∧ y.kind = x.kind) ∨
    ∃ c, e = .call .full (.save c) ∧ x.id = c.id ∧ x.kind = c.kind ∧ x.provider = c.provider := by
  have same : ∀ y ∈ s.pool, y = x → ∃ y ∈ s.pool, y.id = x.id ∧ y.provider = x.provider ∧ y.kind = x.kind :=
    fun y mem eq => ⟨y, mem, by simp [eq]⟩
  have old : x ∈ s.pool → (∃ y ∈ s.pool, y.id = x.id ∧ y.provider = x.provider ∧ y.kind = x.kind) ∨
      ∃ c, e = .call .full (.save c) ∧ x.id = c.id ∧ x.kind = c.kind ∧ x.provider = c.provider :=
    fun h => .inl (same x h rfl)
  cases e with
  | call who cmd =>
    by_cases ok : allowed who cmd = true
    · simp only [step, ok, ↓reduceIte] at mem
      cases cmd with
      | ask tag req at_ =>
        simp only [run1] at mem
        rw [congrArg World.pool (settle_world _ _ _ _ _)] at mem
        exact old mem
      | save c =>
        cases who
        · have saved : x = { c with gen := s.nextGen } → ∃ d, Event.call .full (.save c) = .call .full (.save d) ∧
              x.id = d.id ∧ x.kind = d.kind ∧ x.provider = d.provider :=
            fun eq => ⟨c, rfl, by rw [eq], by rw [eq], by rw [eq]⟩
          simp only [run1, upsert] at mem
          split at mem
          · obtain ⟨y, inside, eq⟩ := List.mem_map.mp mem
            split at eq
            · exact .inr (saved eq.symm)
            · exact old (eq ▸ inside)
          · rcases List.mem_append.mp mem with mem | mem
            · exact old mem
            · exact .inr (saved (List.mem_singleton.mp mem))
        · simp [allowed] at ok
      | remove name => exact old (List.mem_filter.mp mem).1
      | reorder names => exact old (mem_of_pickOrder _ _ mem)
      | rotate provider => exact old (mem_of_rotate _ mem)
      | forget login => exact old mem
      | enableGoogle => simp only [run1] at mem; split at mem <;> exact old mem
      | _ =>
        all_goals
          simp only [run1] at mem
          split at mem <;> exact old mem
    · simp only [step, ok, Bool.false_eq_true, ↓reduceIte] at mem
      exact old mem
  | renewed login gen result =>
    have pool : ∀ (fresh : Option String) (asks : List Ask) (u : State),
        (settleAll now fresh u asks).1.pool = u.pool :=
      fun fresh asks u => congrArg World.pool (settleAll_world now fresh asks u)
    have restaled : ∀ staleAt, x ∈ restale login staleAt s.pool →
        ∃ y ∈ s.pool, y.id = x.id ∧ y.provider = x.provider ∧ y.kind = x.kind := by
      intro staleAt h
      obtain ⟨y, inside, eq⟩ := List.mem_map.mp h
      split at eq <;> subst eq <;> exact ⟨y, inside, rfl, rfl, rfl⟩
    by_cases known : s.renewing.contains (login, gen) = true
    · simp only [step, known, ↓reduceIte, finish] at mem
      split at mem
      · exact old mem
      split at mem
      · cases result with
        | renewed staleAt => simp only [pool] at mem; exact .inl (restaled _ mem)
        | refused => simp only [pool] at mem; exact old mem
        | failed => exact old mem
      · rw [pool] at mem
        exact old mem
    · simp only [step, known, Bool.false_eq_true, ↓reduceIte] at mem
      exact old mem
  | early login =>
    simp only [step] at mem
    rw [congrArg World.pool (renewEarly_keeps s now login).1] at mem
    exact old mem

theorem counts_for_google_stays {s : State} {now e id} (counts : countsForGoogle s.toWorld id = true)
    (noKey : ∀ c, e = .call .full (.save c) → c.id = id → c.kind ≠ .apiKey)
    (provider : ∀ c, e = .call .full (.save c) → c.id = id → google c.provider = true) :
    countsForGoogle (step s now e).1.toWorld id = true := by
  simp only [countsForGoogle, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at counts ⊢
  refine ⟨counts.1, fun x mem same => ?_⟩
  rcases stored_after mem with ⟨y, inside, ids, providers, kinds⟩ | ⟨c, rfl, ids, kinds, providers⟩
  · refine counts.2 y inside ⟨ids.trans same.1, ?_⟩
    simpa [googleLogin, providers, kinds] using same.2
  · have id : c.id = id := ids.symm.trans same.1
    have := same.2
    simp [googleLogin, providers, kinds, provider c rfl id, noKey c rfl id] at this

theorem refused_google_login_keeps_google_off {name id} (isGoogle : googleId id = true) :
    ∀ (events : List (Int × Event)) (s : State), id ∈ s.refused →
    Held s.pool name (fun x => x.id = id ∧ googleLogin x = true) →
    (∀ x ∈ events, (∀ c, x.2 = .call .full (.save c) → c.id ≠ id ∧ c.name ≠ name) ∧
      ∀ gone, x.2 ≠ .call .full (.remove gone)) →
    ∀ {now e t c f p n}, (∀ d, e = .call .full (.save d) → d.id ≠ id ∧ d.name ≠ name) →
    (∀ gone, e ≠ .call .full (.remove gone)) → (e = .call .full (.forget id) → googleId id = true) →
    Output.reply t (.give c f p n) ∈ (step (run s events) now e).2 → googleLogin c.cred = false := by
  intro events
  induction events with
  | nil =>
    intro s refused stored _ now e t c f p n notSigned notRemoved forgotten h
    have refused := refusal_stays (now := now) refused forgotten (fun c eq => (notSigned c eq).1) notRemoved
    obtain ⟨x, mem, _, same, login⟩ := stored_login_stays (now := now)
      (is := fun x => x.id = id ∧ googleLogin x = true) (fun _ _ h => h) stored
      (fun c eq => (notSigned c eq).2) (notRemoved name)
    refine login_needing_sign_in_stops_google mem (.inl ?_) h
    simp [refusedLogin, login, same, refused]
  | cons y rest ih =>
    intro s refused stored kept now e t c f p n notSigned notRemoved forgotten h
    have here := kept y List.mem_cons_self
    exact ih _ (refusal_stays refused (fun _ => isGoogle) (fun c eq => (here.1 c eq).1) here.2)
      (stored_login_stays (is := fun x => x.id = id ∧ googleLogin x = true) (fun _ _ h => h) stored
        (fun c eq => (here.1 c eq).2) (here.2 name))
      (fun z mem => kept z (List.mem_cons_of_mem _ mem)) notSigned notRemoved forgotten h

theorem never_signed_in_login_is_no_candidate {w req} : ∀ d ∈ listed w req, d.cred.sign ≠ .never := by
  intro d mem
  simp only [listed, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at mem
  obtain ⟨_, _, x, ⟨_, ⟨_, signed⟩, _⟩, rfl⟩ := mem
  exact signed

theorem listed_login_is_stored {w req} : ∀ d ∈ listed w req, d.cred ∈ w.pool ∧ d.cred.provider = d.route.provider := by
  intro d mem
  simp only [listed, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at mem
  obtain ⟨_, _, x, ⟨inside, ⟨provider, _⟩, _⟩, rfl⟩ := mem
  exact ⟨List.fst_mem_of_mem_zipIdx inside, provider⟩

theorem never_signed_in_login_stops_nothing {w : World} (none_ : ∀ x ∈ w.pool, x.sign ≠ .out)
    (now : Int) (models : List String) (on : switchedOff w = none) (kept : ∀ x ∈ w.pool, refusedLogin w x = false)
    (unpaused : pause w now = none) (served : missingFor w models = none) : googleStop w now models = none := by
  have refused : w.pool.find? (refusedLogin w) = none := by
    simpa [List.find?_eq_none] using kept
  have out : w.pool.find? signedOut = none := by
    rw [List.find?_eq_none]
    exact fun x mem => by simp [signedOut, none_ x mem]
  simp [googleStop, on, refused, out, unpaused, served]

theorem never_signed_in_login_is_skipped {w now req} {c : Cand} (asked : c.route ∈ req.routes)
    (notExcluded : excluded req c.route = false) (stored : c.cred ∈ w.pool)
    (provider : c.cred.provider = c.route.provider) (admitted : admits w req.only c.cred = true)
    (ready : loginState w now c.route.model c.cred = .ready) (free : stopFor w now req = none)
    (others : ∀ x ∈ w.pool, googleLogin x = true → x ≠ c.cred → x.sign = .never) :
    ∃ d f p n, choose w now req = .give d f p n ∧ d.cred.sign = .on := by
  have turn : inTurn w now req c = true := by
    simp only [inTurn, Bool.or_eq_true, List.all_eq_true]
    refine .inr fun d mem => ?_
    by_cases login : googleLogin d.cred = true
    · by_cases first : ahead w req d c.cred.id = true
      · have differ : d.cred.id ≠ c.cred.id := by
          simp only [ahead, Bool.and_eq_true, bne_iff_ne] at first
          exact first.1
        have inside := listed_login_is_stored d mem
        have other : d.cred ≠ c.cred := fun same => differ (by rw [same])
        exact absurd (others d.cred inside.1 login other) (never_signed_in_login_is_no_candidate d mem)
      · simp [first]
    · simp [login]
  obtain ⟨d, f, p, n, give⟩ := serves_gives (c := c) (w := w) (now := now) (req := req)
    ⟨asked, notExcluded, stored, provider, admitted, fun _ => free, ready, turn⟩
  refine ⟨d, f, p, n, give, ?_⟩
  simpa [Cred.signed] using (ready_usable (choose_serves give).ready).1

end AuthRouter
