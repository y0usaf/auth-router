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
  grind [loginState]

theorem picks_serves {w now req c} (h : c ∈ picks w now req) : Serves w now req c := by
  simp only [picks, readyCands, cands, openRoutes, routeCands, List.mem_filter, List.mem_flatMap, List.mem_map] at h
  obtain ⟨⟨⟨r, ⟨asked, open_⟩, ⟨x, ⟨mem, ok⟩, rfl⟩, notShut⟩, ready⟩, turn⟩ := h
  have := List.fst_mem_of_mem_zipIdx mem
  simp [shut] at notShut
  constructor <;> grind

theorem serves_readyCands {w now req c} (h : Serves w now req c) :
    ∃ pos, (⟨c.route, c.cred, pos⟩ : Cand) ∈ readyCands w now req := by
  obtain ⟨pos, at_⟩ := List.mem_iff_getElem?.mp h.stored
  have := ready_usable h.ready
  refine ⟨pos, ?_⟩
  simp only [readyCands, cands, openRoutes, routeCands, List.mem_filter, List.mem_flatMap, List.mem_map]
  exact ⟨⟨c.route, ⟨h.asked, by simp [h.notExcluded]⟩, ⟨(c.cred, pos), ⟨List.mem_zipIdx_iff_getElem?.mpr at_,
    by simp [h.provider, h.admitted, usable, this]⟩, rfl⟩, by grind [shut, h.unstopped]⟩, by simp [h.ready]⟩

theorem foldl_mem (req : Req) : ∀ (xs : List Cand) (m : Cand),
    xs.foldl (fun m y => if before req y m then y else m) m ∈ m :: xs := by
  intro xs
  induction xs <;> grind

theorem foldl_least (req : Req) : ∀ (xs : List Cand) (m d : Cand), d ∈ m :: xs →
    before req d (xs.foldl (fun m y => if before req y m then y else m) m) = false := by
  intro xs
  induction xs with
  | nil => grind [before]
  | cons y ys ih =>
    intro m d h
    have := ih y y
    have := ih m m
    have := ih y d
    have := ih m d
    grind [before]

theorem best_mem {req l c} (h : best req l = some c) : c ∈ l := by
  cases l with
  | nil => simp [best] at h
  | cons x xs => exact Option.some.inj h ▸ foldl_mem req xs x

theorem best_least {req l c} (h : best req l = some c) : ∀ d ∈ l, before req d c = false := by
  cases l with
  | nil => simp
  | cons x xs =>
    obtain rfl := Option.some.inj h
    exact foldl_least req xs x

theorem serves_picks {w now req c} (h : Serves w now req c) :
    ∃ pos, (⟨c.route, c.cred, pos⟩ : Cand) ∈ picks w now req := by
  have := h.turn
  grind [picks, inTurn, serves_readyCands h]

theorem stopped_not_give {now s c f p n} : stopped now s ≠ .give c f p n := by
  grind [stopped]

theorem refusal_not_give {w now req c f p n} : refusal w now req ≠ .give c f p n := by
  grind [refusal, stopped_not_give]

theorem choose_give {w now req c f p n} (h : choose w now req = .give c f p n) :
    best req (picks w now req) = some c := by
  grind [choose, refusal_not_give]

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
  cases list : picks w now req with
  | nil => simp [list] at mem
  | cons x xs => exact ⟨_, _, _, _, rfl⟩

def Spent (w : World) (now : Int) (req : Req) (id : String) : Prop :=
  waiting (choose w now { req with only := id }) = true ∧ disabledEnd w.holds id now ≤ now

def Passed (w : World) (now : Int) (req : Req) (id : String) : Prop :=
  Spent w now req id ∨ (id ∈ w.refused ∧ googleId id = false)

theorem sooner_waiting {held : Option Answer} {next} (kept : ∀ a, held = some a → waiting a = true)
    (more : waiting next = true) : waiting (sooner held next) = true := by
  unfold sooner
  grind

theorem walk_give {w now req c f p n} : ∀ (ids : List String) (rank : Nat) (held : Option Answer),
    (∀ a, held = some a → waiting a = true) → walk w now req ids rank held = .give c f p n →
    ∃ pre id post, ids = pre ++ id :: post ∧
      (∃ f' p' n', choose w now { req with only := id } = .give c f' p' n') ∧
      ∀ j ∈ pre, Passed w now req j := by
  intro ids
  induction ids with
  | nil =>
    intro rank held
    cases held <;> grind [walk, waiting]
  | cons id rest ih =>
    intro rank held kept h
    have later : ∀ rank held, (∀ a, held = some a → waiting a = true) → Passed w now req id →
        walk w now req rest rank held = .give c f p n →
        ∃ pre id' post, id :: rest = pre ++ id' :: post ∧
          (∃ f' p' n', choose w now { req with only := id' } = .give c f' p' n') ∧
          ∀ j ∈ pre, Passed w now req j := by
      intro rank held kept passed h
      obtain ⟨pre, id', post, eq, give, before_⟩ := ih _ _ kept h
      exact ⟨id :: pre, id', post, by simp [eq], give, by grind⟩
    unfold walk at h
    split at h
    · rename_i found
      exact ⟨[], id, rest, rfl, ⟨_, _, _, (Answer.give.inj h).1 ▸ found⟩, by simp⟩
    all_goals grind [sooner_waiting, Passed, Spent]

theorem first_in_order_wins {w now req id rest rank held c f p n}
    (h : choose w now { req with only := id } = .give c f p n) :
    walk w now req (id :: rest) rank held = .give c (f || decide (rank > 0)) p n := by
  grind [walk, asFallback]

theorem walk_moves_on_when_spent {w now req id rest rank held}
    (limited : waiting (choose w now { req with only := id }) = true)
    (notDisabled : disabledEnd w.holds id now ≤ now) :
    walk w now req (id :: rest) rank held =
      walk w now req rest (rank + 1) (some (sooner held (choose w now { req with only := id }))) := by
  grind [walk, waiting]

theorem walk_stops_at_disabled {w now req id rest rank held}
    (limited : waiting (choose w now { req with only := id }) = true)
    (disabled : disabledEnd w.holds id now > now) :
    walk w now req (id :: rest) rank held =
      .disabled id (disabledEnd w.holds id now - now) (primaryOf (choose w now { req with only := id })) := by
  grind [walk, waiting]

theorem walk_moves_past_a_refused_login {w now req id rest rank held}
    (nothing : choose w now { req with only := id } = .nothing) (refused : id ∈ w.refused)
    (other : googleId id = false) (notDisabled : disabledEnd w.holds id now ≤ now) :
    walk w now req (id :: rest) rank held = walk w now req rest (rank + 1) held := by
  grind [walk, waiting]

theorem ordered_moves_on_only_when_spent_or_refused {w now req c f p n}
    (isList : ordered req.only = true) (h : answer w now req = .give c f p n) :
    ∃ pre id post, order req.only = pre ++ id :: post ∧
      Serves w now { req with only := id } c ∧ ∀ j ∈ pre, Passed w now req j := by
  unfold answer at h
  split at h
  · simp at h
  obtain ⟨pre, id, post, eq, ⟨_, _, _, give⟩, spent⟩ := walk_give _ 0 none (by simp) (by simpa [isList] using h)
  exact ⟨pre, id, post, eq, choose_serves give, spent⟩

theorem answer_serves {w now req c f p n} (h : answer w now req = .give c f p n) :
    ∃ only, Serves w now { req with only } c ∧
      (if ordered req.only then only ∈ order req.only else only = req.only) := by
  by_cases isList : ordered req.only = true
  · obtain ⟨pre, id, post, eq, serves, _⟩ := ordered_moves_on_only_when_spent_or_refused isList h
    exact ⟨id, serves, by simp [isList, eq]⟩
  · unfold answer at h
    exact ⟨req.only, choose_serves (by grind : choose w now req = .give c f p n), by simp [isList]⟩

theorem foldl_max_ge (p : Hold → Bool) : ∀ (l : List Hold) (m : Int),
    m ≤ l.foldl (fun m h => if p h then max m h.ends else m) m ∧
    ∀ h ∈ l, p h = true → h.ends ≤ l.foldl (fun m h => if p h then max m h.ends else m) m := by
  intro l
  induction l <;> grind

theorem serves_not_held {w now req c} (serves : Serves w now req c) :
    ∀ h ∈ w.holds, h.id = c.cred.id → (h.model = "" ∨ h.model = c.route.model) → h.ends ≤ now := by
  have := ready_usable serves.ready
  have := (foldl_max_ge (fun h => applies c.cred.id c.route.model h && decide (h.ends > now)) w.holds 0).2
  grind [holdEnd, applies]

theorem serves_not_refused {w now req c} (serves : Serves w now req c) :
    c.cred.id ∉ w.refused ∧ c.cred.signed = true ∧ lacks w c.cred c.route.model = false := by
  grind [ready_usable serves.ready]

theorem serves_past_a_stop {w now req c s} (serves : Serves w now req c)
    (stop : stopFor w now req = some s) : googleLogin c.cred = false := by
  grind [serves.unstopped]

theorem serves_only {w now req c} (serves : Serves w now req c) (some_ : req.only ≠ "")
    (same : ∃ x ∈ w.pool, x.id = req.only ∧ x.provider = c.cred.provider) : c.cred.id = req.only := by
  have := serves.admitted
  grind [admits]

theorem unmatched_only_is_an_error {w now req id} (asked : id ∈ wanted req.only)
    (unknown : names w req id = false) : ∃ name kind, answer w now req = .unknownOnly name kind := by
  cases found : unmatched w req with
  | none => grind [unmatched]
  | some name => exact ⟨name, _, by simp only [answer, found]; rfl⟩

theorem given_only_is_matched {w now req c f p n} (h : answer w now req = .give c f p n)
    (some_ : req.only ≠ "") : wanted req.only ≠ [] ∧ ∀ id ∈ wanted req.only, names w req id = true := by
  unfold answer unmatched at h
  grind

theorem one_provider_only_never_gives_another_login {w now req c f p n} {provider : String}
    (token : req.chain = false) (one : ∀ r ∈ req.routes, r.provider = provider) (some_ : req.only ≠ "")
    (h : answer w now req = .give c f p n) : c.cred.id ∈ wanted req.only := by
  obtain ⟨only, serves, eq⟩ := answer_serves h
  have mem : only ∈ wanted req.only ∧ only ≠ "" := by grind [wanted, order]
  have := (given_only_is_matched h some_).2 only mem.1
  have := one _ serves.asked
  have := serves.provider
  have := fun x a b c => serves_only serves mem.2 ⟨x, a, b, c⟩
  cases routes : req.routes <;> simp_all [names]
  grind

theorem settle_world (look now fresh s a) : (settle look now fresh s a).1.toWorld = s.toWorld := by
  grind [settle]

theorem settleAll_world (now fresh) : ∀ (asks : List Ask) (s : State),
    (settleAll now fresh s asks).1.toWorld = s.toWorld := by
  intro asks
  induction asks <;> grind [settleAll, settle_world]

theorem settle_reply {look now fresh s a t ans}
    (h : Output.reply t ans ∈ (settle look now fresh s a).2) :
    t = a.tag ∧ ans = answer s.toWorld look a.req := by
  grind [settle]

theorem settleAll_reply {now fresh t ans} : ∀ (asks : List Ask) (s : State),
    Output.reply t ans ∈ (settleAll now fresh s asks).2 →
    ∃ a ∈ asks, t = a.tag ∧ ans = answer s.toWorld now a.req := by
  intro asks
  induction asks <;> grind [settleAll, settle_world, → settle_reply]

theorem renewEarly_keeps (s : State) (now : Int) (id : String) :
    (renewEarly s now id).1.toWorld = s.toWorld ∧ (renewEarly s now id).1.pending = s.pending := by
  grind [renewEarly]

theorem renewEarly_never_replies {s : State} {now id t ans} : Output.reply t ans ∉ (renewEarly s now id).2 := by
  grind [renewEarly]

def lookTime : Event → Int → Int
  | .call who (.ask _ _ at_), now => lookAt who at_ now
  | _, now => now

theorem step_reply {s now e t ans} (h : Output.reply t ans ∈ (step s now e).2) :
    ∃ req, ans = answer (step s now e).1.toWorld (lookTime e now) req := by
  cases e with
  | call who cmd => cases cmd <;> grind [step, run1, settle_world, → settle_reply, lookTime]
  | renewed id gen result => cases result <;> grind [step, finish, settleAll_world, → settleAll_reply, lookTime]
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
      (hold.model = "" ∨ hold.model = c.route.model) → hold.ends ≤ lookTime e now := by
  obtain ⟨_, serves⟩ := every_login_handed_out_is_ready h
  exact serves_not_held serves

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
  induction l <;> grind

theorem sameSlot_iff {a b : Hold} :
    sameSlot a b = true ↔ a.id = b.id ∧ a.model = b.model ∧ (a.kind = .disabled ↔ b.kind = .disabled) := by
  grind [sameSlot]

theorem record_cases (holds : List Hold) (now : Int) (new : Hold) :
    record holds now new = holds.filter (alive now) ∨
    ∃ added, record holds now new = placed (holds.filter (alive now)) added ∧
      added.id = new.id ∧ added.model = new.model ∧ added.kind = new.kind ∧ new.ends ≤ added.ends ∧
      (new.kind = .stop → ∀ x ∈ holds.filter (alive now), sameSlot x new = true → x.ends ≤ added.ends) := by
  have := foldl_ends_ge ((holds.filter (alive now)).filter (sameSlot · new)) new.ends
  grind [record, stretched]

theorem record_keeps_switched_off {holds now new id} (off : ∃ h ∈ holds, h.lasting = true ∧ h.id = id) :
    ∃ h ∈ record holds now new, h.lasting = true ∧ h.id = id := by
  have := record_cases holds now new
  grind [placed, alive, sameSlot_iff, Hold.lasting]

def Paused (holds : List Hold) (id : String) (ends : Int) : Prop :=
  ∃ h ∈ holds, h.id = id ∧ h.kind = .stop ∧ ends ≤ h.ends

theorem record_keeps_pause {holds now new id ends} (paused : Paused holds id ends) (running : now < ends) :
    Paused (record holds now new) id ends := by
  have := record_cases holds now new
  grind [Paused, placed, alive, sameSlot_iff, record, outranks]

theorem record_disabled_google_is_lasting {holds now ends id} (isGoogle : googleId id = true) :
    ∃ h ∈ record holds now (holdOf id "" ends .disabled), h.lasting = true ∧ h.id = id := by
  have new : holdOf id "" ends .disabled = ⟨id, "", untilEnabled, .disabled⟩ := by simp [holdOf, isGoogle]
  have : Hold.mk id "" untilEnabled .disabled ∈ placed (holds.filter (alive now)) ⟨id, "", untilEnabled, .disabled⟩ :=
    List.mem_cons_self
  grind [record, outranks, sameSlot_iff, Hold.lasting]

theorem record_pauses_google {holds now ends id} (isGoogle : googleId id = true) :
    (∃ h ∈ record holds now (holdOf id "" ends .stop), h.lasting = true ∧ h.id = id) ∨
    Paused (record holds now (holdOf id "" ends .stop)) id ends := by
  have new : holdOf id "" ends .stop = ⟨id, "", ends, .stop⟩ := rfl
  simp only [record, new, beq_self_eq_true, ↓reduceIte]
  split
  · grind [disabledThere, Hold.lasting]
  · exact .inr ⟨_, List.mem_cons_self, rfl, rfl, (foldl_ends_ge _ _).1⟩

theorem dropHolds_keeps_switched_off {holds now dropped id} (off : ∃ h ∈ holds, h.lasting = true ∧ h.id = id) :
    ∃ h ∈ dropHolds holds now dropped, h.lasting = true ∧ h.id = id := by
  grind [dropHolds]

theorem forgetAll_keeps (now : Int) (l : List Cred) : ∀ (s : State),
    (∀ id, (∃ h ∈ s.holds, h.lasting = true ∧ h.id = id) →
      ∃ h ∈ (l.foldl (fun t c => forgetId t now c.id) s).holds, h.lasting = true ∧ h.id = id) ∧
    (l.foldl (fun t c => forgetId t now c.id) s).renewing = s.renewing ∧
    (l.foldl (fun t c => forgetId t now c.id) s).pending = s.pending := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    intro s
    have := ih (forgetId s now x.id)
    exact ⟨fun id h => this.1 id (dropHolds_keeps_switched_off h), this.2⟩

theorem answer_keeps_the_exclusion {w now req c f p n} (h : answer w now req = .give c f p n) (some_ : req.exclude ≠ "") :
    c.route.provider ≠ req.exclude ∧ c.cred.provider ≠ req.exclude := by
  obtain ⟨_, serves, _⟩ := answer_serves h
  have := serves.notExcluded
  have := serves.provider
  simp_all [excluded]

theorem settle_waits {look now fresh s a b} (mem : b ∈ (settle look now fresh s a).1.pending) :
    b ∈ s.pending ∨ b.tag = a.tag ∧ b.req = a.req := by
  grind [settle]

theorem settleAll_waits {now fresh b} : ∀ (asks : List Ask) (s : State), b ∈ (settleAll now fresh s asks).1.pending →
    b ∈ s.pending ∨ ∃ a ∈ asks, b.tag = a.tag ∧ b.req = a.req := by
  intro asks
  induction asks <;> grind [settleAll, → settle_waits]

theorem excluded_provider_is_never_chosen {s now e tag provider} (some_ : provider ≠ "")
    (waiting : ∀ a ∈ s.pending, a.tag = tag → a.req.exclude = provider)
    (asked : ∀ who req at_, e = .call who (.ask tag req at_) → req.exclude = provider) :
    (∀ c f p n, Output.reply tag (.give c f p n) ∈ (step s now e).2 →
      c.route.provider ≠ provider ∧ c.cred.provider ≠ provider) ∧
    ∀ a ∈ (step s now e).1.pending, a.tag = tag → a.req.exclude = provider := by
  have kept := @answer_keeps_the_exclusion
  cases e with
  | call who cmd =>
    have := fun l => (forgetAll_keeps now l s).2
    cases cmd with
    | ask t req at_ => have := asked who req at_; grind [step, run1, → settle_reply, → settle_waits]
    | _ => grind [step, run1, forgetId, holding]
  | renewed id gen result =>
    cases result <;> grind [step, finish, closed, waitingOn, → settleAll_reply, → settleAll_waits]
  | early id => grind [step, renewEarly_keeps, renewEarly_never_replies]

theorem renewal_changes_no_hold (s : State) (now : Int) (id : String) (gen : Nat) (result : Renewal) :
    (step s now (.renewed id gen result)).1.holds = s.holds ∧
    (step s now (.renewed id gen result)).1.missing = s.missing := by
  cases result <;> simp only [step, finish] <;> (repeat' split) <;> simp [settleAll_world, closed]

theorem switched_off_stays {s now e id} (off : ∃ h ∈ s.holds, h.lasting = true ∧ h.id = id)
    (notEnable : e ≠ .call .full .enableGoogle) :
    ∃ h ∈ (step s now e).1.holds, h.lasting = true ∧ h.id = id := by
  cases e with
  | call who cmd =>
    cases cmd <;> cases who <;> simp only [step, allowed, run1, settle_world, Bool.false_eq_true, ↓reduceIte] <;>
      try split
    all_goals first
      | exact off
      | exact record_keeps_switched_off off
      | exact dropHolds_keeps_switched_off off
      | exact (forgetAll_keeps now _ s).1 id off
      | exact absurd rfl notEnable
  | renewed login gen result => simpa [renewal_changes_no_hold] using off
  | early login => simpa [step, renewEarly_keeps] using off

theorem switched_off_stays_off {id} : ∀ (events : List (Int × Event)) (s : State),
    (∃ h ∈ s.holds, h.lasting = true ∧ h.id = id) →
    (∀ x ∈ events, x.2 ≠ .call .full .enableGoogle) →
    ∃ h ∈ (run s events).holds, h.lasting = true ∧ h.id = id := by
  intro events
  induction events with
  | nil => exact fun _ off _ => off
  | cons x rest ih =>
    exact fun s off kept => ih _ (switched_off_stays off (kept x (by simp))) fun y mem => kept y (by simp [mem])

def Signs (id : String) (e : Event) : Prop :=
  e = .call .full (.forget id) ∨ (∃ c, e = .call .full (.save c) ∧ c.id = id) ∨
    ∃ name, e = .call .full (.remove name)

theorem pause_stays {s now e id ends} (paused : Paused s.holds id ends) (running : now < ends)
    (kept : ¬ Signs id e) : Paused (step s now e).1.holds id ends := by
  cases e with
  | call who cmd =>
    cases cmd <;> cases who <;>
      grind [step, allowed, run1, settle_world, record_keeps_pause, Signs, enable, Paused, Hold.lasting, holding,
        forgetId, dropHolds]
  | renewed login gen result => simpa [renewal_changes_no_hold] using paused
  | early login => simpa [step, renewEarly_keeps] using paused

theorem pause_lasts_until_it_ends {id ends} : ∀ (events : List (Int × Event)) (s : State),
    Paused s.holds id ends → (∀ x ∈ events, x.1 < ends ∧ ¬ Signs id x.2) → Paused (run s events).holds id ends := by
  intro events
  induction events <;> grind [run, pause_stays]

theorem step_keeps_missing {s : State} {now e m} (kept : ¬ Signs m.id e) (mem : m ∈ s.missing) :
    m ∈ (step s now e).1.missing := by
  cases e with
  | call who cmd => cases cmd <;> cases who <;> grind [step, allowed, run1, settle_world, Signs, holding, forgetId]
  | renewed id gen result => simpa [renewal_changes_no_hold] using mem
  | early id => simpa [step, renewEarly_keeps] using mem

theorem enable_google_ends_it (s now)
    (served : ∀ x ∈ s.pool, refusedLogin s.toWorld x = false ∧ signedOut x = false) :
    ∀ h ∈ (step s now (.call .full .enableGoogle)).1.holds, h.lasting = false := by
  grind [step, allowed, run1, waitsFor, enable]

theorem enable_google_waits {s : State} {now named} (waits : waitsFor s = some named) :
    step s now (.call .full .enableGoogle) = (s, [.signInFirst named]) := by
  grind [step, allowed, run1]

theorem enable_google_waits_for_a_login_that_needs_sign_in {s : State} {now x} (mem : x ∈ s.pool)
    (needs : refusedLogin s.toWorld x = true ∨ signedOut x = true) :
    ∃ named, step s now (.call .full .enableGoogle) = (s, [.signInFirst named]) := by
  cases first : waitsFor s with
  | some named => exact ⟨named, enable_google_waits first⟩
  | none =>
    simp only [waitsFor, Option.map_eq_none_iff, List.find?_eq_none] at first
    grind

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
  have free := serves.unstopped login
  have isGoogle : google c.route.provider = true := by grind [serves.provider, googleLogin]
  rw [stopFor, ite_eq_left (List.any_eq_true.mpr ⟨_, serves.asked, isGoogle⟩)] at free
  have model : c.route.model ∈ (req.routes.filter (google ·.provider)).map (·.model) := by grind [serves.asked]
  have := google_stop_none free
  simp only [switchedOff, pause, missingFor, Option.map_eq_none_iff, List.find?_eq_none,
    List.findSome?_eq_none_iff] at this
  grind

theorem no_google_login_while_switched_off {s now e t c f p n id}
    (off : ∃ h ∈ (step s now e).1.holds, h.lasting = true ∧ h.id = id)
    (counts : countsForGoogle (step s now e).1.toWorld id = true)
    (h : Output.reply t (.give c f p n) ∈ (step s now e).2) : googleLogin c.cred = false := by
  have := nothing_stands_against_a_given_google_login h
  grind

theorem no_google_login_during_a_pause {s now e t c f p n id ends}
    (paused : Paused (step s now e).1.holds id ends) (running : lookTime e now < ends)
    (counts : countsForGoogle (step s now e).1.toWorld id = true)
    (h : Output.reply t (.give c f p n) ∈ (step s now e).2) : googleLogin c.cred = false := by
  have := nothing_stands_against_a_given_google_login h
  grind [Paused]

theorem google_model_not_found_takes_the_model {s now e t c f p n m}
    (mem : m ∈ (step s now e).1.missing) (some_ : m.model ≠ "")
    (counts : countsForGoogle (step s now e).1.toWorld m.id = true)
    (h : Output.reply t (.give c f p n) ∈ (step s now e).2) (login : googleLogin c.cred = true) :
    c.route.model ≠ m.model := by
  have := nothing_stands_against_a_given_google_login h login
  grind

theorem login_needing_sign_in_stops_google {s now e t c f p n x}
    (mem : x ∈ (step s now e).1.pool)
    (needs : refusedLogin (step s now e).1.toWorld x = true ∨ signedOut x = true)
    (h : Output.reply t (.give c f p n) ∈ (step s now e).2) : googleLogin c.cred = false := by
  have := nothing_stands_against_a_given_google_login h
  grind

theorem payment_or_organisation_refusal_pauses_google {s now who id model reset cooldown cmd}
    (report : cmd = .limit id model 402 reset cooldown ∨ cmd = .orgRefused id cooldown)
    (fits : inRange cooldown = true) (isGoogle : googleId (resolve s.pool id) = true) :
    let after := (step s now (.call who cmd)).1.holds
    let ends := if cmd matches .orgRefused .. then now + cooldown else limitEnd now reset cooldown
    (∃ h ∈ after, h.lasting = true ∧ h.id = resolve s.pool id) ∨ Paused after (resolve s.pool id) ends := by
  rcases report with rfl | rfl <;> cases who <;>
    simp only [step, allowed, ↓reduceIte, run1, fits, holding, orgKind, isGoogle] <;>
    exact record_pauses_google isGoogle

theorem disabling_a_google_login_switches_it_off {s now who id model cooldown}
    (fits : inRange cooldown = true) (positive : 0 < cooldown) (isGoogle : googleId (resolve s.pool id) = true) :
    ∃ h ∈ (step s now (.call who (.disable id model cooldown))).1.holds,
      h.lasting = true ∧ h.id = resolve s.pool id := by
  have same : holdOf (resolve s.pool id) model (now + cooldown) .disabled =
      holdOf (resolve s.pool id) "" (now + cooldown) .disabled := by simp [holdOf, isGoogle]
  cases who <;>
    simpa [step, allowed, run1, fits, positive, holding, same] using record_disabled_google_is_lasting isGoogle

theorem google_refusal_answers_every_waiter_with_an_error {s now id gen}
    (known : s.renewing.contains (id, gen) = true) (isGoogle : googleId id = true) :
    let outs := (step s now (.renewed id gen .refused)).2
    (∀ a ∈ s.pending, a.waits = id → Output.renewFailed a.tag id ∈ outs) ∧ ∀ t ans, Output.reply t ans ∉ outs := by
  grind [step, finish, waitingOn]

theorem refused_login_is_set_aside {s now id gen}
    (known : s.renewing.contains (id, gen) = true) (cur : current s id gen = true) :
    id ∈ (step s now (.renewed id gen .refused)).1.refused := by
  grind [step, finish, settleAll_world]

theorem every_google_provider_counts :
    ∀ p ∈ ["antigravity-acp", "google-antigravity", "google-gemini-cli"], google p = true := by
  decide

theorem every_google_login_counts (name : String) :
    ∀ p ∈ ["antigravity-acp", "google-antigravity", "google-gemini-cli"], googleId (p ++ ":" ++ name) = true := by
  simp [googleId, googleProviders, acp]

theorem stopped_google_answers_why {w now req s} (stop : stopFor w now req = some s)
    (noKeys : ∀ c ∈ w.pool, google c.provider = true → c.kind ≠ .apiKey)
    (onlyGoogle : ∀ r ∈ openRoutes req, google r.provider = true) (someRoute : openRoutes req ≠ []) :
    choose w now req = stopped now s := by
  have none_ : cands w now req = [] := by
    simp only [cands, List.flatMap_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false]
    intro r asked x mem
    simp only [routeCands, List.mem_map, List.mem_filter] at mem
    obtain ⟨y, ⟨inside, _⟩, rfl⟩ := mem
    have := List.fst_mem_of_mem_zipIdx inside
    simp only [shut, stop]
    grind [googleLogin]
  simp [choose, picks, offered, readyCands, waits, none_, best, refusal, someRoute, stop]

theorem needs_sign_in_of_mem {w : World} {x} (mem : x ∈ w.pool)
    (needs : refusedLogin w x = true ∨ signedOut x = true) (now : Int) (models : List String)
    (on : switchedOff w = none) :
    ∃ y ∈ w.pool, (refusedLogin w y = true ∨ signedOut y = true) ∧
      ∃ s, googleStop w now models = some s ∧ stopped now s = .signIn y.id := by
  unfold googleStop
  rw [on]
  cases refused : w.pool.find? (refusedLogin w) with
  | some y => exact ⟨y, by grind, .inl (List.find?_some refused), _, rfl, rfl⟩
  | none =>
    cases out : w.pool.find? signedOut with
    | some y => exact ⟨y, by grind, .inr (List.find?_some out), _, rfl, rfl⟩
    | none => grind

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
  have why : ∀ only, choose w now { req with only } = .signIn y.id := fun only =>
    said ▸ stopped_google_answers_why (by simpa [stopFor, asked] using stop) noKeys onlyGoogle someRoute
  refine ⟨y, inPool, isOut, ?_⟩
  have : choose w now req = .signIn y.id := why req.only
  have : ordered "" = false := by decide
  cases list : order req.only <;> grind [answer, unmatched, wanted, walk]

theorem restricted_cannot_administer {s now cmd} (no : allowed .restricted cmd = false) :
    step s now (.call .restricted cmd) = (s, [.denied]) := by
  grind [step]

theorem restricted_keeps_logins (s now cmd) :
    (step s now (.call .restricted cmd)).1.pool = s.pool ∧
    (step s now (.call .restricted cmd)).1.refused = s.refused := by
  cases cmd <;> grind [step, allowed, run1, settle_world, holding]

theorem disabled_hold_survives_record {holds now new x} (mem : x ∈ holds)
    (disabled : x.kind = .disabled) (live : x.ends > now) :
    ∃ y ∈ record holds now new, sameSlot y x = true ∧ y.kind = .disabled ∧ x.ends ≤ y.ends := by
  have := record_cases holds now new
  grind [placed, alive, sameSlot_iff, record, outranks]

theorem report_is_held (holds now) (new : Hold) (notStop : new.kind ≠ .stop)
    (free : ∀ x ∈ holds, sameSlot x new = true → x.kind ≠ .stop) :
    ∃ y ∈ record holds now new, sameSlot y new = true ∧ new.ends ≤ y.ends := by
  grind [record, placed, outranks, sameSlot_iff]

theorem limit_and_disabled_hold_are_both_kept {holds now new x} (mem : x ∈ holds)
    (disabled : x.kind = .disabled) (live : x.ends > now) (limit : new.kind ≠ .disabled)
    (notStop : new.kind ≠ .stop) (free : ∀ y ∈ holds, sameSlot y new = true → y.kind ≠ .stop) :
    x ∈ record holds now new ∧ ∃ y ∈ record holds now new, sameSlot y new = true ∧ new.ends ≤ y.ends := by
  have := report_is_held holds now new notStop free
  have := record_cases holds now new
  grind [placed, alive, sameSlot_iff]

theorem longer_hold_wins {holds now new x id model} (mem : x ∈ holds)
    (disabled : x.kind = .disabled) (live : x.ends > now) (limit : new.kind ≠ .disabled)
    (notStop : new.kind ≠ .stop) (free : ∀ y ∈ holds, sameSlot y new = true → y.kind ≠ .stop)
    (newLive : new.ends > now) (onOld : applies id model x = true) (onNew : applies id model new = true) :
    x.ends ≤ holdEnd (record holds now new) id model now ∧
    new.ends ≤ holdEnd (record holds now new) id model now := by
  have := limit_and_disabled_hold_are_both_kept mem disabled live limit notStop free
  have := (foldl_max_ge (fun h => applies id model h && decide (h.ends > now)) (record holds now new) 0).2
  have := newLive
  grind [sameSlot_iff, applies, holdEnd]

theorem usage_limit_while_disabled_is_kept {s now who id model status reset cooldown x}
    (fits : inRange cooldown = true)
    (usage : status = 429 ∨ (status = 402 ∧ googleId (resolve s.pool id) = false))
    (mem : x ∈ s.holds) (disabled : x.kind = .disabled) (live : x.ends > now)
    (free : ∀ h ∈ s.holds, h.id = resolve s.pool id → h.model = model → h.kind ≠ .stop) :
    let after := (step s now (.call who (.limit id model status reset cooldown))).1.holds
    x ∈ after ∧ ∃ y ∈ after, y.id = resolve s.pool id ∧ y.model = model ∧ y.kind ≠ .disabled ∧
      limitEnd now reset cooldown ≤ y.ends := by
  intro after
  have := limit_and_disabled_hold_are_both_kept
    (new := ⟨resolve s.pool id, model, limitEnd now reset cooldown, limitKind now reset⟩) mem disabled live
  cases who <;> grind [step, allowed, run1, holding, holdOf, limitKind, sameSlot_iff]

def Sound (s : State) : Prop :=
  (s.renewing.map (·.1)).Nodup ∧ ∀ a ∈ s.pending, a.waits ∈ s.renewing.map (·.1)

theorem settle_sound {look now fresh s a} (sound : Sound s) : Sound (settle look now fresh s a).1 := by
  unfold settle
  repeat' split
  all_goals simp_all [Sound]
  all_goals grind

theorem settleAll_sound {now fresh} : ∀ (asks : List Ask) (s : State), Sound s →
    Sound (settleAll now fresh s asks).1 := by
  intro asks
  induction asks <;> grind [settleAll, settle_sound]

theorem closed_sound {s id} (sound : Sound s) : Sound (closed s id) := by
  refine ⟨sound.1.sublist (List.filter_sublist.map _), fun a mem => ?_⟩
  simp only [closed, List.mem_filter, bne_iff_ne] at mem
  obtain ⟨x, inside, same⟩ := List.mem_map.mp (sound.2 a mem.1)
  exact List.mem_map.mpr ⟨x, by simp [closed, inside, same, mem.2], same⟩

theorem renewEarly_sound {s : State} {now id} (sound : Sound s) : Sound (renewEarly s now id).1 := by
  unfold renewEarly
  repeat' split
  all_goals simp_all [Sound]

theorem step_sound {s now e} (sound : Sound s) : Sound (step s now e).1 := by
  have kept := fun id => closed_sound (id := id) sound
  cases e with
  | call who cmd =>
    have := fun l => (forgetAll_keeps now l s).2
    cases cmd <;> grind [step, run1, settle_sound, Sound, forgetId, holding]
  | renewed id gen result => cases result <;> grind [step, finish, settleAll_sound, Sound]
  | early id => exact renewEarly_sound sound

theorem never_two_renewals_and_no_orphans : ∀ (events : List (Int × Event)) (s : State),
    Sound s → Sound (run s events) := by
  intro events
  induction events <;> grind [run, step_sound]

theorem start_sound : Sound {} := by
  simp [Sound]

theorem settle_pending (look now fresh s a) :
    ∀ b ∈ s.pending, b ∈ (settle look now fresh s a).1.pending := by
  grind [settle]

theorem settleAll_pending (now fresh) : ∀ (asks : List Ask) (s : State),
    ∀ b ∈ s.pending, b ∈ (settleAll now fresh s asks).1.pending := by
  intro asks
  induction asks <;> grind [settleAll, settle_pending]

theorem settle_fate (look now fresh s a) :
    Output.reply a.tag (answer s.toWorld look a.req) ∈ (settle look now fresh s a).2 ∨
    ∃ c f p n, answer s.toWorld look a.req = .give c f p n ∧
      { a with waits := c.cred.id } ∈ (settle look now fresh s a).1.pending := by
  grind [settle]

theorem settleAll_fate (now fresh) : ∀ (asks : List Ask) (s : State), ∀ a ∈ asks,
    Output.reply a.tag (answer s.toWorld now a.req) ∈ (settleAll now fresh s asks).2 ∨
    ∃ c f p n, answer s.toWorld now a.req = .give c f p n ∧
      { a with waits := c.cred.id } ∈ (settleAll now fresh s asks).1.pending := by
  intro asks
  induction asks with
  | nil => simp
  | cons x rest ih =>
    intro s
    have := settle_fate now now fresh s x
    grind [settleAll, settle_world, settleAll_pending]

theorem renewal_answers_every_waiter {s now id gen result a}
    (known : s.renewing.contains (id, gen) = true) (mem : a ∈ s.pending) (waits : a.waits = id) :
    (∃ ans, Output.reply a.tag ans ∈ (step s now (.renewed id gen result)).2) ∨
    (∃ next, { a with waits := next } ∈ (step s now (.renewed id gen result)).1.pending) ∨
    Output.renewFailed a.tag id ∈ (step s now (.renewed id gen result)).2 := by
  have := fun fresh t => settleAll_fate now fresh (waitingOn s id) t a (by simp [waitingOn, mem, waits])
  cases result <;> grind [step, finish, waitingOn]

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
  obtain ⟨d, f, p, n, give⟩ := serves_gives other
  have := (serves_not_refused (choose_serves give)).1
  have := settleAll_fate now none (waitingOn s id) { closed s id with refused := id :: s.refused } a
    (by simp [waitingOn, mem, waits])
  grind [step, finish, closed, settleAll_world, refuse, answer, unmatched, names]

theorem invalid_grant_never_errors_elsewhere {s now id gen t i} (notGoogle : googleId id = false) :
    Output.renewFailed t i ∉ (step s now (.renewed id gen .refused)).2 := by
  have none_ : ∀ (asks : List Ask) (u : State), Output.renewFailed t i ∉ (settleAll now none u asks).2 := by
    intro asks
    induction asks <;> grind [settleAll, settle]
  grind [step, finish]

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
  have := serves.turn
  exact ⟨req, serves, by grind [inTurn, limited]⟩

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
  | call who cmd => cases cmd <;> cases who <;> grind [step, allowed, run1, settle_world, holding, forgetId]
  | renewed login gen result => cases result <;> grind [step, finish, settleAll_world, closed]
  | early login => simpa [step, renewEarly_keeps] using refused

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
  induction names <;> grind [pickOrder]

theorem mem_rotate {x : Cred} {pool : List Cred} (provider : String) (mem : x ∈ pool) : x ∈ rotate provider pool := by
  grind [rotate]

theorem mem_of_pickOrder {x : Cred} : ∀ (names : List String) (pool : List Cred),
    x ∈ pickOrder names pool → x ∈ pool := by
  intro names
  induction names <;> grind [pickOrder, List.mem_of_mem_erase]

theorem mem_of_rotate {x : Cred} {pool : List Cred} (provider : String) (mem : x ∈ rotate provider pool) :
    x ∈ pool := by
  grind [rotate, List.mem_of_mem_erase]

def Held (pool : List Cred) (name : String) (is : Cred → Prop) : Prop := ∃ x ∈ pool, x.name = name ∧ is x

theorem stored_login_stays {s : State} {now e name} {is : Cred → Prop}
    (stale : ∀ c at_, is c → is { c with staleAt := at_ }) (out : Held s.pool name is)
    (notSigned : ∀ c, e = .call .full (.save c) → c.name ≠ name) (notRemoved : e ≠ .call .full (.remove name)) :
    Held (step s now e).1.pool name is := by
  have : ∀ gone x, named s.pool gone x = entry gone (s.pool.any (entry gone true)) x := fun _ _ => rfl
  cases e with
  | call who cmd =>
    cases cmd <;> cases who <;>
      grind [step, allowed, run1, settle_world, Held, upsert, entry, holding, forgetId, mem_pickOrder, mem_rotate]
  | renewed login gen result => cases result <;> grind [step, finish, settleAll_world, closed, restale, Held]
  | early login => simpa [step, renewEarly_keeps] using out

theorem stored_after {s : State} {now e x} (mem : x ∈ (step s now e).1.pool) :
    (∃ y ∈ s.pool, y.id = x.id ∧ y.provider = x.provider ∧ y.kind = x.kind) ∨
    ∃ c, e = .call .full (.save c) ∧ x.id = c.id ∧ x.kind = c.kind ∧ x.provider = c.provider := by
  cases e with
  | call who cmd =>
    cases cmd <;> cases who <;>
      grind [step, allowed, run1, settle_world, upsert, holding, forgetId, mem_of_pickOrder, mem_of_rotate]
  | renewed login gen result => cases result <;> grind [step, finish, settleAll_world, closed, restale]
  | early login => grind [step, renewEarly_keeps]

theorem counts_for_google_stays {s : State} {now e id} (counts : countsForGoogle s.toWorld id = true)
    (noKey : ∀ c, e = .call .full (.save c) → c.id = id → c.kind ≠ .apiKey)
    (provider : ∀ c, e = .call .full (.save c) → c.id = id → google c.provider = true) :
    countsForGoogle (step s now e).1.toWorld id = true := by
  have := @stored_after s now e
  grind [countsForGoogle, googleLogin]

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
    exact login_needing_sign_in_stops_google mem (.inl (by simp [refusedLogin, login, same, refused])) h
  | cons y rest ih =>
    intro s refused stored kept _ _ _ _ _ _ _
    have here := kept y List.mem_cons_self
    exact ih _ (refusal_stays refused (fun _ => isGoogle) (fun c eq => (here.1 c eq).1) here.2)
      (stored_login_stays (is := fun x => x.id = id ∧ googleLogin x = true) (fun _ _ h => h) stored
        (fun c eq => (here.1 c eq).2) (here.2 name)) fun z mem => kept z (List.mem_cons_of_mem _ mem)

theorem never_signed_in_login_is_no_candidate {w req} : ∀ d ∈ listed w req, d.cred.sign ≠ .never := by
  grind [listed]

theorem listed_login_is_stored {w req} : ∀ d ∈ listed w req, d.cred ∈ w.pool ∧ d.cred.provider = d.route.provider := by
  grind [listed, List.fst_mem_of_mem_zipIdx]

theorem never_signed_in_login_stops_nothing {w : World} (none_ : ∀ x ∈ w.pool, x.sign ≠ .out)
    (now : Int) (models : List String) (on : switchedOff w = none) (kept : ∀ x ∈ w.pool, refusedLogin w x = false)
    (unpaused : pause w now = none) (served : missingFor w models = none) : googleStop w now models = none := by
  grind [googleStop, signedOut]

theorem never_signed_in_login_is_skipped {w now req} {c : Cand} (asked : c.route ∈ req.routes)
    (notExcluded : excluded req c.route = false) (stored : c.cred ∈ w.pool)
    (provider : c.cred.provider = c.route.provider) (admitted : admits w req.only c.cred = true)
    (ready : loginState w now c.route.model c.cred = .ready) (free : stopFor w now req = none)
    (others : ∀ x ∈ w.pool, googleLogin x = true → x ≠ c.cred → x.sign = .never) :
    ∃ d f p n, choose w now req = .give d f p n ∧ d.cred.sign = .on := by
  have turn : inTurn w now req c = true := by
    grind [inTurn, ahead, listed_login_is_stored, never_signed_in_login_is_no_candidate]
  obtain ⟨d, f, p, n, give⟩ := serves_gives (c := c) (w := w) (now := now) (req := req)
    ⟨asked, notExcluded, stored, provider, admitted, fun _ => free, ready, turn⟩
  exact ⟨d, f, p, n, give, by simpa [Cred.signed] using (ready_usable (choose_serves give).ready).1⟩

theorem late_reply_never_replaces_a_newer_sign_in {started now reply : Grant} (newer : now ≠ started) :
    (afterReply started now reply).access = now.access ∧ (afterReply started now reply).expires = now.expires ∧
      (now.refresh ≠ started.refresh → afterReply started now reply = now) := by
  grind [afterReply]

theorem reply_to_the_stored_sign_in_is_stored (now reply) : afterReply now now reply = reply := by
  simp [afterReply]

theorem working_refresh_token_is_never_lost {started now reply : Grant} {works : String → Prop}
    (issued : works reply.refresh) (stored : now.refresh ≠ started.refresh → works now.refresh) :
    works (afterReply started now reply).refresh := by
  grind [afterReply]

end AuthRouter
