import AuthRouter.Machine

namespace AuthRouter

structure Serves (w : World) (now : Int) (req : Req) (c : Cand) : Prop where
  asked : c.route ∈ req.routes
  notExcluded : excluded req c.route = false
  stored : c.cred ∈ w.pool
  provider : c.cred.provider = c.route.provider
  admitted : admits req.only c.cred = true
  google : google c.route.provider = true → googleOff w = none
  ready : loginState w now c.route.model c.cred = .ready

theorem ready_usable {w now model c} (h : loginState w now model c = .ready) :
    c.signed = true ∧ c.id ∉ w.refused ∧ lacks w c.id model = false ∧
      ¬ holdEnd w.holds c.id model now > now := by
  unfold loginState at h
  repeat' split at h
  all_goals simp_all

theorem readyCands_serves {w now req c} (h : c ∈ readyCands w now req) : Serves w now req c := by
  simp only [readyCands, List.mem_filter, beq_iff_eq] at h
  obtain ⟨h, ready⟩ := h
  simp only [cands, openRoutes, List.mem_flatMap, List.mem_filter, Bool.not_eq_true'] at h
  obtain ⟨r, ⟨asked, open_⟩, h⟩ := h
  split at h
  · simp at h
  · rename_i notShut
    simp only [routeCands, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨x, ⟨mem, ⟨prov, _⟩, adm⟩, rfl⟩ := h
    refine ⟨asked, open_, List.fst_mem_of_mem_zipIdx mem, prov, adm, fun google => ?_, ready⟩
    have google : AuthRouter.google r.provider = true := google
    simpa [shut, google] using notShut

theorem serves_readyCands {w now req c} (h : Serves w now req c) :
    ∃ pos, (⟨c.route, c.cred, pos⟩ : Cand) ∈ readyCands w now req := by
  obtain ⟨pos, at_⟩ := List.mem_iff_getElem?.mp h.stored
  refine ⟨pos, ?_⟩
  have usable_ : usable w c.cred = true := by
    have := ready_usable h.ready
    simp [usable, this.1, this.2.1]
  have open_ : c.route ∈ openRoutes req := by
    simp [openRoutes, h.asked, h.notExcluded]
  have notShut : shut w c.route = false := by
    by_cases google : AuthRouter.google c.route.provider = true
    · simp [shut, h.google google]
    · simp [shut, google]
  simp only [readyCands, List.mem_filter, beq_iff_eq]
  refine ⟨?_, h.ready⟩
  simp only [cands, List.mem_flatMap]
  refine ⟨c.route, open_, ?_⟩
  simp only [notShut, Bool.false_eq_true, ↓reduceIte, routeCands, List.mem_map, List.mem_filter]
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

theorem refusal_not_give {w req c f p n} : refusal w req ≠ .give c f p n := by
  unfold refusal
  repeat' split
  all_goals simp

theorem choose_give {w now req c f p n} (h : choose w now req = .give c f p n) :
    best req (readyCands w now req) = some c := by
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
  readyCands_serves (best_mem (choose_give h))

theorem choose_first {w now req c f p n} (h : choose w now req = .give c f p n) :
    ∀ d ∈ readyCands w now req, before req d c = false :=
  best_least (choose_give h)

theorem serves_gives {w now req c} (h : Serves w now req c) :
    ∃ d f p n, choose w now req = .give d f p n := by
  obtain ⟨pos, mem⟩ := serves_readyCands h
  unfold choose
  split
  · exact ⟨_, _, _, _, rfl⟩
  · rename_i none_
    cases list : readyCands w now req with
    | nil => simp [list] at mem
    | cons x xs => simp [list, best] at none_

def Spent (w : World) (now : Int) (req : Req) (id : String) : Prop :=
  (∃ r p, choose w now { req with only := id } = .wait r p) ∧ disabledEnd w.holds id now ≤ now

theorem walk_give {w now req c f p n} : ∀ (ids : List String) (rank : Nat) (held : Option (Int × Int)),
    walk w now req ids rank held = .give c f p n →
    ∃ pre id post, ids = pre ++ id :: post ∧
      (∃ f' p' n', choose w now { req with only := id } = .give c f' p' n') ∧
      ∀ j ∈ pre, Spent w now req j := by
  intro ids
  induction ids with
  | nil =>
    intro rank held h
    cases held <;> simp [walk] at h
  | cons id rest ih =>
    intro rank held h
    unfold walk at h
    split at h
    · rename_i d f' p' n' found
      simp only [asFallback, Answer.give.injEq] at h
      exact ⟨[], id, rest, rfl, ⟨f', p', n', h.1 ▸ found⟩, by simp⟩
    · simp at h
    · rename_i notGive notDisabled
      split at h
      · simp at h
      · rename_i notOff
        split at h
        · rename_i r p found
          obtain ⟨pre, id', post, eq, give, spent⟩ := ih _ _ h
          refine ⟨id :: pre, id', post, by simp [eq], give, fun j mem => ?_⟩
          rcases List.mem_cons.mp mem with rfl | mem
          · exact ⟨⟨r, p, found⟩, by omega⟩
          · exact spent j mem
        · exact absurd h (notGive _ _ _ _)

theorem first_in_order_wins {w now req id rest rank held c f p n}
    (h : choose w now { req with only := id } = .give c f p n) :
    walk w now req (id :: rest) rank held = .give c (f || decide (rank > 0)) p n := by
  simp [walk, h, asFallback]

theorem walk_moves_on_when_spent {w now req id rest rank held r p}
    (limited : choose w now { req with only := id } = .wait r p)
    (notDisabled : disabledEnd w.holds id now ≤ now) :
    walk w now req (id :: rest) rank held = walk w now req rest (rank + 1) (some (sooner held r p)) := by
  have : ¬ disabledEnd w.holds id now > now := by omega
  simp [walk, limited, this]

theorem walk_stops_at_disabled {w now req id rest rank held r p}
    (limited : choose w now { req with only := id } = .wait r p)
    (disabled : disabledEnd w.holds id now > now) :
    walk w now req (id :: rest) rank held = .disabled id (disabledEnd w.holds id now - now) p := by
  simp [walk, limited, disabled, primaryOf]

theorem ordered_moves_on_only_when_spent {w now req c f p n}
    (isList : ordered req.only = true) (h : answer w now req = .give c f p n) :
    ∃ pre id post, order req.only = pre ++ id :: post ∧
      Serves w now { req with only := id } c ∧ ∀ j ∈ pre, Spent w now req j := by
  simp only [answer, isList, ↓reduceIte] at h
  obtain ⟨pre, id, post, eq, ⟨_, _, _, give⟩, spent⟩ := walk_give _ _ _ h
  exact ⟨pre, id, post, eq, choose_serves give, spent⟩

theorem answer_serves {w now req c f p n} (h : answer w now req = .give c f p n) :
    ∃ only, Serves w now { req with only } c ∧
      (if ordered req.only then only ∈ order req.only else only = req.only) := by
  by_cases isList : ordered req.only = true
  · obtain ⟨pre, id, post, eq, serves, _⟩ := ordered_moves_on_only_when_spent isList h
    exact ⟨id, serves, by simp [isList, eq]⟩
  · simp only [answer, isList, Bool.false_eq_true, ↓reduceIte] at h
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
    c.cred.id ∉ w.refused ∧ c.cred.signed = true ∧ lacks w c.cred.id c.route.model = false :=
  have := ready_usable serves.ready
  ⟨this.2.1, this.1, this.2.2.1⟩

theorem serves_not_google {w now req c} (serves : Serves w now req c)
    (off : ∃ h ∈ w.holds, h.lasting = true) : google c.cred.provider = false := by
  refine Bool.eq_false_iff.mpr fun isGoogle => ?_
  have open_ := serves.google (serves.provider ▸ isGoogle)
  obtain ⟨h, mem, lasting⟩ := off
  simp only [googleOff, Option.map_eq_none_iff, List.find?_eq_none] at open_
  exact open_ h mem lasting

theorem serves_only {w now req c} (serves : Serves w now req c)
    (some_ : req.only ≠ "") (same : narrows req.only c.cred.provider = true) :
    c.cred.id = req.only := by
  have := serves.admitted
  simp_all [admits]

theorem only_never_another {w now req c f p n} (h : answer w now req = .give c f p n)
    (single : ordered req.only = false) (some_ : req.only ≠ "")
    (same : narrows req.only c.cred.provider = true) : c.cred.id = req.only := by
  obtain ⟨only, serves, eq⟩ := answer_serves h
  simp only [single, Bool.false_eq_true, ↓reduceIte] at eq
  subst eq
  exact serves_only serves some_ same

theorem ordered_never_another {w now req c f p n} (h : answer w now req = .give c f p n)
    (isList : ordered req.only = true)
    (same : ∀ id ∈ order req.only, id ≠ "" ∧ narrows id c.cred.provider = true) :
    c.cred.id ∈ order req.only := by
  obtain ⟨only, serves, mem⟩ := answer_serves h
  simp only [isList, ↓reduceIte] at mem
  exact serves_only serves (same _ mem).1 (same _ mem).2 ▸ mem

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

def GoogleOff (s : State) : Prop := ∃ h ∈ s.holds, h.lasting = true

theorem sameSlot_iff {a b : Hold} :
    sameSlot a b = true ↔ a.id = b.id ∧ a.model = b.model ∧ (a.kind = .disabled ↔ b.kind = .disabled) := by
  simp only [sameSlot, Bool.and_eq_true, beq_iff_eq, and_assoc]
  rw [Bool.eq_iff_iff (a := a.kind == .disabled)]
  simp only [beq_iff_eq]

theorem record_keeps_lasting {holds now new} (off : ∃ h ∈ holds, h.lasting = true) :
    ∃ h ∈ record holds now new, h.lasting = true := by
  obtain ⟨x, mem, lasting⟩ := off
  have live : x ∈ holds.filter (alive now) := by simp [alive, mem, lasting]
  simp only [record]
  split
  · exact ⟨x, live, lasting⟩
  · by_cases slot : sameSlot x new = true
    · have old : x.kind = .disabled ∧ googleId x.id = true := by
        simpa [Hold.lasting] using lasting
      obtain ⟨id, _, kinds⟩ := sameSlot_iff.mp slot
      refine ⟨new, List.mem_cons_self, ?_⟩
      simp [Hold.lasting, kinds.mp old.1, ← id, old.2]
    · exact ⟨x, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨live, by simpa using slot⟩), lasting⟩

theorem dropHolds_keeps_lasting {holds now id} (off : ∃ h ∈ holds, h.lasting = true) :
    ∃ h ∈ dropHolds holds now id, h.lasting = true := by
  obtain ⟨x, mem, lasting⟩ := off
  exact ⟨x, by simp [dropHolds, mem, lasting], lasting⟩

theorem forgetAll_keeps (now : Int) (l : List Cred) : ∀ (s : State),
    (GoogleOff s → GoogleOff (l.foldl (fun t c => forgetId t now c.id) s)) ∧
    (l.foldl (fun t c => forgetId t now c.id) s).renewing = s.renewing ∧
    (l.foldl (fun t c => forgetId t now c.id) s).pending = s.pending := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro s
    simp only [List.foldl_cons]
    obtain ⟨off, renewing, pending⟩ := ih (forgetId s now x.id)
    exact ⟨fun h => off (dropHolds_keeps_lasting h), renewing, pending⟩

theorem shutIfGoogle_keeps_off {s : State} {now id result} (off : GoogleOff s) :
    GoogleOff (shutIfGoogle s now id result) := by
  unfold shutIfGoogle
  split
  · exact record_keeps_lasting off
  · exact off

theorem google_stays_off {s now e} (off : GoogleOff s) (notEnable : e ≠ .call .full .enableGoogle) :
    GoogleOff (step s now e).1 := by
  cases e with
  | call who cmd =>
    by_cases ok : allowed who cmd = true
    · simp only [step, ok, ↓reduceIte]
      cases cmd with
      | ask tag req at_ => unfold GoogleOff run1; rw [settle_world]; exact off
      | enableGoogle => cases who <;> simp [allowed] at ok notEnable
      | limit id model status reset cooldown =>
        simp only [run1]; split
        · exact record_keeps_lasting off
        · exact off
      | disable id model cooldown =>
        simp only [run1]; split
        · exact record_keeps_lasting off
        · exact off
      | orgRefused id cooldown =>
        simp only [run1]; split
        · exact record_keeps_lasting off
        · exact off
      | noModel id model => simp only [run1]; split <;> exact off
      | forget id => exact dropHolds_keeps_lasting off
      | save c => exact dropHolds_keeps_lasting off
      | remove name => exact (forgetAll_keeps now _ s).1 off
      | reorder names => exact off
      | rotate provider => exact off
    · simp only [step, ok, Bool.false_eq_true, ↓reduceIte]
      exact off
  | renewed id gen result =>
    by_cases known : s.renewing.contains (id, gen) = true
    · have kept : GoogleOff (shutIfGoogle (closed s id) now id result) := shutIfGoogle_keeps_off off
      simp only [step, known, ↓reduceIte, finish]
      by_cases cur : current s id gen = true
      · simp only [cur, ↓reduceIte]
        cases result <;> unfold GoogleOff <;> (try simp only [settleAll_world]) <;> exact kept
      · simp only [cur, Bool.false_eq_true, ↓reduceIte]
        unfold GoogleOff
        rw [settleAll_world]
        exact kept
    · simp only [step, known, Bool.false_eq_true, ↓reduceIte]
      exact off

theorem google_stays_off_forever : ∀ (events : List (Int × Event)) (s : State), GoogleOff s →
    (∀ x ∈ events, x.2 ≠ .call .full .enableGoogle) → GoogleOff (run s events) := by
  intro events
  induction events with
  | nil => exact fun _ off _ => off
  | cons x rest ih =>
    intro s off notEnable
    exact ih _ (google_stays_off off (notEnable x List.mem_cons_self))
      fun y mem => notEnable y (List.mem_cons_of_mem _ mem)

theorem enable_google_ends_it (s now) :
    ¬ GoogleOff (step s now (.call .full .enableGoogle)).1 := by
  simp only [GoogleOff, step, allowed, ↓reduceIte, run1, enable, not_exists, not_and, Bool.not_eq_true]
  intro h mem
  split at mem
  · simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at mem
    exact mem.2.1
  · rename_i none_
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at none_
    exact none_ h mem

theorem no_google_while_off {s now e t c f p n} (off : GoogleOff s)
    (h : Output.reply t (.give c f p n) ∈ (step s now e).2) : google c.cred.provider = false := by
  by_cases enable_ : e = .call .full .enableGoogle
  · subst enable_
    simp [step, allowed, run1] at h
  · have ⟨_, serves⟩ := every_login_handed_out_is_ready h
    exact serves_not_google serves (google_stays_off off enable_)

theorem no_google_in_a_step_that_leaves_it_off {s now e t c f p n} (off : GoogleOff (step s now e).1)
    (h : Output.reply t (.give c f p n) ∈ (step s now e).2) : google c.cred.provider = false :=
  have ⟨_, serves⟩ := every_login_handed_out_is_ready h
  serves_not_google serves off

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

theorem record_disabled_google_is_lasting {holds now ends id} (isGoogle : googleId id = true) :
    ∃ h ∈ record holds now (holdOf id "" ends .disabled), h.lasting = true := by
  have new : holdOf id "" ends .disabled = ⟨id, "", untilEnabled, .disabled⟩ := by simp [holdOf, isGoogle]
  rw [new]
  simp only [record]
  split
  · rename_i found
    obtain ⟨x, mem, wins⟩ := List.any_eq_true.mp found
    simp only [outranks, Bool.and_eq_true] at wins
    obtain ⟨same, _, kinds⟩ := sameSlot_iff.mp wins.1.1
    exact ⟨x, mem, by simp [Hold.lasting, kinds.mpr, same, isGoogle]⟩
  · exact ⟨_, List.mem_cons_self, by simp [Hold.lasting, isGoogle]⟩

theorem refused_google_login_shuts_google {s now id gen}
    (known : s.renewing.contains (id, gen) = true) (isGoogle : googleId id = true) :
    GoogleOff (step s now (.renewed id gen .refused)).1 := by
  have off : GoogleOff (shutIfGoogle (closed s id) now id .refused) := by
    unfold shutIfGoogle
    simp only [isGoogle, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    exact record_disabled_google_is_lasting isGoogle
  simp only [step, known, ↓reduceIte, finish]
  split
  · unfold GoogleOff
    simp only [settleAll_world]
    exact off
  · unfold GoogleOff
    rw [settleAll_world]
    exact off

theorem refused_google_login_answers_with_no_google_login {s now id gen t c f p n}
    (known : s.renewing.contains (id, gen) = true) (isGoogle : googleId id = true)
    (h : Output.reply t (.give c f p n) ∈ (step s now (.renewed id gen .refused)).2) :
    google c.cred.provider = false :=
  no_google_in_a_step_that_leaves_it_off (refused_google_login_shuts_google known isGoogle) h

theorem refused_google_login_never_leads_to_another {s now id gen later e t c f p n} {events : List (Int × Event)}
    (known : s.renewing.contains (id, gen) = true) (isGoogle : googleId id = true)
    (notEnabled : ∀ x ∈ events, x.2 ≠ .call .full .enableGoogle)
    (h : Output.reply t (.give c f p n) ∈
      (step (run (step s now (.renewed id gen .refused)).1 events) later e).2) :
    google c.cred.provider = false :=
  no_google_while_off
    (google_stays_off_forever events _ (refused_google_login_shuts_google known isGoogle) notEnabled) h

theorem organisation_refusal_of_google_shuts_google {s now who id cooldown}
    (fits : inRange cooldown = true) (isGoogle : googleId (resolve s.pool id) = true) :
    GoogleOff (step s now (.call who (.orgRefused id cooldown))).1 := by
  have ok : allowed who (.orgRefused id cooldown) = true := by cases who <;> rfl
  simp only [step, ok, ↓reduceIte, run1, fits, orgKind, isGoogle]
  exact record_disabled_google_is_lasting isGoogle

theorem choose_google_off {w now req} (off : ∃ h ∈ w.holds, h.lasting = true)
    (onlyGoogle : ∀ r ∈ openRoutes req, google r.provider = true) (someRoute : openRoutes req ≠ []) :
    ∃ held, choose w now req = .disabled held maxCooldownMs 0 := by
  obtain ⟨held, found⟩ : ∃ held, googleOff w = some held := by
    obtain ⟨h, mem, lasting⟩ := off
    cases first : w.holds.find? Hold.lasting with
    | none => exact absurd lasting (List.find?_eq_none.mp first h mem)
    | some x => exact ⟨x.id, by simp [googleOff, first]⟩
  have none_ : cands w req = [] := by
    simp only [cands, List.flatMap_eq_nil_iff]
    intro r mem
    simp [shut, onlyGoogle r mem, found]
  have anyGoogle : (openRoutes req).any (google ·.provider) = true := by
    obtain ⟨r, mem⟩ := List.exists_mem_of_ne_nil _ someRoute
    exact List.any_eq_true.mpr ⟨r, mem, onlyGoogle r mem⟩
  refine ⟨held, ?_⟩
  simp [choose, readyCands, waits, none_, best, refusal, anyGoogle, found]

theorem google_off_answers_disabled {w now req} (off : ∃ h ∈ w.holds, h.lasting = true)
    (onlyGoogle : ∀ r ∈ openRoutes req, google r.provider = true) (someRoute : openRoutes req ≠ [])
    (named : ordered req.only = true → order req.only ≠ []) :
    ∃ held retry primary, answer w now req = .disabled held retry primary := by
  unfold answer
  split
  · rename_i isList
    cases list : order req.only with
    | nil => exact absurd list (named isList)
    | cons id rest =>
      obtain ⟨held, eq⟩ := choose_google_off (now := now) (req := { req with only := id }) off onlyGoogle someRoute
      exact ⟨held, maxCooldownMs, 0, by simp [walk, eq]⟩
  · obtain ⟨held, eq⟩ := choose_google_off (now := now) off onlyGoogle someRoute
    exact ⟨held, maxCooldownMs, 0, eq⟩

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
  simp only [record]
  split
  · exact ⟨x, kept, self, disabled, Int.le_refl _⟩
  · rename_i none_
    by_cases slot : sameSlot x new = true
    · have keeps : outranks new x = false := by
        simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at none_
        exact none_ x kept
      obtain ⟨id, model, kinds⟩ := sameSlot_iff.mp slot
      have kind : new.kind = .disabled := kinds.mp disabled
      refine ⟨new, List.mem_cons_self, sameSlot_iff.mpr ⟨id.symm, model.symm, kinds.symm⟩, kind, ?_⟩
      simp [outranks, slot, kind] at keeps
      exact keeps
    · exact ⟨x, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨kept, by simpa using slot⟩),
        self, disabled, Int.le_refl _⟩

theorem report_is_held (holds now) (new : Hold) :
    ∃ y ∈ record holds now new, sameSlot y new = true ∧ new.ends ≤ y.ends := by
  have self : sameSlot new new = true := by simp [sameSlot]
  simp only [record]
  split
  · rename_i found
    obtain ⟨x, mem, wins⟩ := List.any_eq_true.mp found
    simp only [outranks, Bool.and_eq_true, decide_eq_true_eq] at wins
    exact ⟨x, mem, wins.1.1, Int.le_of_lt wins.2⟩
  · exact ⟨new, List.mem_cons_self, self, Int.le_refl _⟩

theorem limit_and_disabled_hold_are_both_kept {holds now new x} (mem : x ∈ holds)
    (disabled : x.kind = .disabled) (live : x.ends > now) (limit : new.kind ≠ .disabled) :
    x ∈ record holds now new ∧ ∃ y ∈ record holds now new, sameSlot y new = true ∧ new.ends ≤ y.ends := by
  refine ⟨?_, report_is_held holds now new⟩
  have kept : x ∈ holds.filter (alive now) := by simp [alive, mem, live]
  have other : sameSlot x new = false := by
    refine Bool.eq_false_iff.mpr fun slot => limit ?_
    exact (sameSlot_iff.mp slot).2.2.mp disabled
  simp only [record]
  split
  · exact kept
  · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨kept, by simp [other]⟩)

theorem longer_hold_wins {holds now new x id model} (mem : x ∈ holds)
    (disabled : x.kind = .disabled) (live : x.ends > now) (limit : new.kind ≠ .disabled)
    (newLive : new.ends > now) (onOld : applies id model x = true) (onNew : applies id model new = true) :
    x.ends ≤ holdEnd (record holds now new) id model now ∧
    new.ends ≤ holdEnd (record holds now new) id model now := by
  obtain ⟨oldKept, y, yMem, slot, later⟩ :=
    limit_and_disabled_hold_are_both_kept mem disabled live limit
  have onY : applies id model y = true := by
    obtain ⟨sameId, sameModel, _⟩ := sameSlot_iff.mp slot
    simpa [applies, sameId, sameModel] using onNew
  have yLive : y.ends > now := Int.lt_of_lt_of_le newLive later
  have most := (foldl_max_ge (fun h => applies id model h && decide (h.ends > now)) (record holds now new) 0).2
  exact ⟨most x oldKept (by simp [onOld, live]),
    Int.le_trans later (most y yMem (by simp [onY, yLive]))⟩

theorem usage_limit_while_disabled_is_kept {s now who id model status reset cooldown x}
    (fits : inRange cooldown = true) (usage : status = 429 ∨ status = 402)
    (mem : x ∈ s.holds) (disabled : x.kind = .disabled) (live : x.ends > now) :
    let after := (step s now (.call who (.limit id model status reset cooldown))).1.holds
    x ∈ after ∧ ∃ y ∈ after, y.id = resolve s.pool id ∧ y.model = model ∧ y.kind ≠ .disabled ∧
      limitEnd now reset cooldown ≤ y.ends := by
  have ok : allowed who (.limit id model status reset cooldown) = true := by cases who <;> rfl
  have counted : (inRange cooldown && (status == 429 || status == 402)) = true := by
    rcases usage with rfl | rfl <;> simp [fits]
  have notDisabled : limitKind now reset ≠ .disabled := by
    unfold limitKind
    split <;> simp
  have new : holdOf (resolve s.pool id) model (limitEnd now reset cooldown) (limitKind now reset) =
      ⟨resolve s.pool id, model, limitEnd now reset cooldown, limitKind now reset⟩ := by
    simp [holdOf, notDisabled]
  simp only [step, ok, ↓reduceIte, run1, counted, holding, new]
  obtain ⟨oldKept, y, yMem, slot, later⟩ :=
    limit_and_disabled_hold_are_both_kept
      (new := ⟨resolve s.pool id, model, limitEnd now reset cooldown, limitKind now reset⟩)
      mem disabled live notDisabled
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

theorem shutIfGoogle_sound {s : State} {now id result} (sound : Sound s) :
    Sound (shutIfGoogle s now id result) := by
  unfold shutIfGoogle
  split <;> exact sound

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
    · have kept : Sound (shutIfGoogle (closed s id) now id result) := shutIfGoogle_sound (closed_sound sound)
      simp only [step, known, ↓reduceIte, finish]
      split
      · cases result with
        | renewed staleAt => exact settleAll_sound _ _ kept
        | refused => exact settleAll_sound _ _ kept
        | failed => exact kept
      · exact settleAll_sound _ _ kept
    · simp only [step, known, Bool.false_eq_true, ↓reduceIte]
      exact sound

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
  generalize shutIfGoogle (closed s id) now id result = u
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
    have open_ : shutIfGoogle (closed s id) now id .refused = closed s id := by
      simp [shutIfGoogle, notGoogle]
    simp only [after, step, known, ↓reduceIte, finish, cur, open_]
    rfl
  have world : ({ closed s id with refused := id :: s.refused } : State).toWorld = refuse s id := rfl
  refine ⟨?_, ?_⟩
  · rw [eq]
    simp only [settleAll_world]
    exact List.mem_cons_self
  · obtain ⟨d, f, p, n, give⟩ := serves_gives other
    have given : answer (refuse s id) now a.req = .give d f p n := by
      simp [answer, single, give]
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

theorem invalid_grant_never_errors {s now id gen t i} :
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
  · simp only [step, known, ↓reduceIte, finish]
    split
    · simp only [List.mem_cons, reduceCtorEq, false_or]
      exact none_ _ _
    · exact none_ _ _
  · have unknown : (id, gen) ∉ s.renewing := by simpa using known
    simp [step, unknown]

theorem invalid_grant_is_classified (error_ staleAt) (h : error_ = "invalid_grant") :
    classify 400 error_ false staleAt = .refused := by
  simp [classify, h]

end AuthRouter
