{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TripleCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels

private
  module AxisOdd where
    -- A reduced operation which vanishes when the first argument lies
    -- in the bottom sphere is odd in its second argument. Pass to the
    -- cofiber in the first variable. This leaves only degree two in
    -- the second variable, so it is detected on the sphere there.
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Data.Unit using (tt)
    import Cubical.HITs.Pushout as P
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
    open import StemSeven.LineInversion

    module On (T : Pointed₀) (l : isOfHLevel 10 (typ (Ω T))) (b d : Axis) where
      private
        module B = Axis b
        module C = Axis d
        L = typ (Ω T)
        Y = typ B.A
        V = typ C.A
        M = C.A →∙ Ω T ∙
        W = B.A →∙ M ∙
        U = D →∙ M ∙

        abstract
          short : isOfHLevel 8 (typ M)
          short = isConnected→∙ {A = C.A} {B = Ω T} 3 7 C.c l

          tiny : isOfHLevel 4 (typ U)
          tiny = isConnected→∙ {A = D} {B = M} 5 3 conn short

      module Input (h : X → Y → V → L) (p : (x : X) (z : V) → h x (pt B.A) z ≡ refl)
        (q : (x : X) (y : Y) → h x y (pt C.A) ≡ refl)
        (r : (t : Z) (y : Y) (z : V) → h (ι t) y z ≡ refl) where
        H : X → typ W
        H x = (λ y → h x y , q x y) ,
          →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (p x))

        abstract
          bottom : (t : Z) → H (ι t) ≡ pt W
          bottom t = →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath _ _))
            (funExt λ y → →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt (r t y)))

          short² : isOfHLevel 6 (typ W)
          short² = isConnected→∙ {A = B.A} {B = M} 3 5 B.c short

        private
          G : typ D → typ W
          G (P.inl tt) = pt W
          G (P.inr x) = H x
          G (P.push t i) = bottom t (~ i)

          g : Y → typ D → V → L
          g y u z = fst (fst (G u) y) z

          first : Y → typ U
          first y = (λ u → fst (G u) (B.swap y)) , refl

          second : Y → typ U
          second y = (λ u → (λ z → sym (g y u z)) , cong sym (snd (fst (G u) y))) ,
            →∙Homogeneous≡ (isHomogeneousPath _ _) refl

          start : (t : Z) → first (B.line t) ≡ second (B.line t)
          start t = →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath _ _)) (funExt λ u →
            →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ z →
              cong (λ y → g y u z) (B.change t) ∙ sign (λ a → g (B.line a) u z)
                (cong (λ y → g y u z) B.basepoint ∙ cong (λ k → fst k z) (snd (G u))) t))

        abstract
          odd : (x : X) (y : Y) (z : V) → h x (B.swap y) z ≡ sym (h x y z)
          odd x y z = cong (λ k → fst (fst k (P.inr x)) z)
            (B.extend (typ U) tiny first second start y)

private
  module LineSquare where
    -- If a map out of K(ℤ,2) is constant on the bottom sphere and
    -- takes values in a 4-type, negation acts trivially on it.
    open import Cubical.Foundations.Isomorphism using (invIso; isoToEquiv)
    open import Cubical.Foundations.GroupoidLaws
    open import Cubical.Foundations.Path using (Square→compPath; compPathl-cancel; sym≡cong-sym)
    open import Cubical.Foundations.Equiv
    open import Cubical.HITs.S1 using (S¹; base; loop; isGroupoidS¹)
    open import Cubical.HITs.Susp using (north; merid)
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.Join as Jn
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; -ₖ_; rCancelₖ; ∙≡+₂; rCancel≡refl)
    open import Cubical.ZCohomology.Properties using (isConnectedKn; Kn≃ΩKn+1; Kn→ΩKn+10ₖ)
    open import HopfInvariantOne.Geometry.GaneaJoinConnectivity using (connected-join)
    open import StemSeven.JoinConjugate using (Scales; combine)
    open import StemSeven.LineInversion using (K; X; o; Z; ι)
    open import StemSeven.LoopCoefficient using (null-loop)
    import StemSeven.CompareProjective as C
    import StemSeven.ProjectiveNull as N

    private
      A = typ (Ω K)
      τ : A → A
      τ p = cong (-ₖ_ {n = 2}) p
      cA : isConnected 2 A
      cA = isConnectedPath 2 (isConnectedKn 1) o o

      inverse : {T : Type₀} {t : T} (p q : t ≡ t) → p ∙ q ≡ refl → q ≡ sym p
      inverse p q e = sym (compPathl-cancel (sym p) q) ∙ cong (sym p ∙_) e ∙ sym (rUnit _)

      inverted : (p : A) → τ p ≡ sym p
      inverted p = inverse p (τ p) (∙≡+₂ 0 p (τ p) ∙ rUnit _
        ∙ cong ((cong₂ _+ₖ_ p (τ p)) ∙_) (sym (rCancel≡refl 0))
        ∙ Square→compPath {p = cong₂ _+ₖ_ p (τ p)} {q = refl} {r = b} {s = b}
           (λ i j → rCancelₖ 2 (p i) j)
        ∙ cong (_∙ refl) (rCancel≡refl 0) ∙ sym (rUnit refl))
        where
        b : A
        b = rCancelₖ 2 (0ₖ 2)

      reverse : S¹ → S¹
      reverse base = base
      reverse (loop i) = loop (~ i)

      unit : {X : Type₀} {e : X} (v : e ≡ e) → refl ≡ v →
        Σ[ u ∈ (v ≡ sym v) ] ((q : v ≡ v) → PathP (λ i → u i ≡ u i) (sym q) (cong sym q))
      unit {e = e} v = J {x = refl {x = e}} (λ v _ →
        Σ[ u ∈ (v ≡ sym v) ] ((q : v ≡ v) → PathP (λ i → u i ≡ u i) (sym q) (cong sym q)))
        (refl , sym≡cong-sym)

      natural : {X : Type₀} {e : X} (f : S¹ → e ≡ e) → f base ≡ refl →
        (a : S¹) → f (reverse a) ≡ sym (f a)
      natural f u base = fst (unit _ (sym u))
      natural f u (loop j) i = snd (unit _ (sym u)) (cong f loop) i j

      chart : S¹ ≃ A
      chart = compEquiv (isoToEquiv (invIso (Tr.truncIdempotentIso 3 isGroupoidS¹))) (Kn≃ΩKn+1 {n = 1})
      at-base : fst chart base ≡ refl
      at-base = Kn→ΩKn+10ₖ 1

      scale : {X : Type₀} {e : X} (f : typ (Ω K) → e ≡ e) → f refl ≡ refl →
        (ω : typ (Ω K)) → f (τ ω) ≡ sym (f ω)
      scale f p ω = cong f (inverted ω ∙ cong sym (sym path) ∙ sym (natural (fst chart) at-base a))
        ∙ natural (λ x → f (fst chart x)) (cong f at-base ∙ p) a ∙ cong (λ x → sym (f x)) path
        where
        a : S¹
        a = invEq chart ω
        path : fst chart a ≡ ω
        path = secEq chart ω

      W = Jn.join A A
      flip : W → W
      flip = Jn.join→ τ τ

      abstract
        general : (U : Pointed₀) (e : typ U → typ U) → Scales U e 2 →
          {B : Type₀} {b : B} (f : typ U → b ≡ b) → (w : typ U) → f (e w) ≡ f w
        general U e test {B} {b} f w = sym (compPathl-cancel v (f (e w)))
          ∙ cong (v ∙_) (test {B} {b} (λ t → sym v ∙ f t) (lCancel v) w)
          ∙ compPathl-cancel v (f w)
          where
          v : b ≡ b
          v = f (pt U)

        rotate : {B : Type₀} {b : B} (f : W → b ≡ b) → (w : W) → f (flip w) ≡ f w
        rotate = general (Jn.join∙ (Ω K) (Ω K)) flip (combine (Ω K) (Ω K) τ τ 1 scale scale)

    module At (Y : Type₀) (l : isOfHLevel 6 Y) (f : X → Y)
      (y : Y) (p : (z : Z) → f (ι z) ≡ y) where
      private
        module F = N.On K f (f o)
        g : X → Y
        g x = f (-ₖ x)
        module B = C.On K f g

        small : (a : A) → cong f a ≡ refl
        small a = cong (cong f) (sym (secEq chart a))
          ∙ null-loop (λ z → f (ι z)) y p north (merid (invEq chart a) ∙ sym (merid base))

        h : F.At 1
        h = F.extend 0 (F.begin refl) (refl , λ a → cong (λ q → sym q ∙ refl) (small a) ∙ sym (lUnit _))
        k : (w : F.P.HP 1) → g (fst w) ≡ f o
        k (x , t) = h ((-ₖ x) , Jn.join→ (cong (-ₖ_ {n = 2})) (cong (-ₖ_ {n = 2})) t)

        second : B.At 2
        second = B.compare 1 (f o) refl refl h k
          (λ w → cong (refl ∙_) (sym (rotate (F.obstruction 1 h) w)))

      abstract
        invariant : (x : X) → f (-ₖ x) ≡ f x
        invariant x = sym (B.finish 2 6 (connected-join 4 2 (connected-join 2 2 cA cA) cA)
          (isConnectedSubtr 2 1 (isConnectedKn 1)) (isOfHLevelPath 6 l _ _) second x)

private
  module TripleOdd where
    -- An anti-invariant operation is zero once it vanishes on the
    -- line in the first variable. There, the quotient leaves room for
    -- degree two in each of the other variables. The two signs cancel.
    open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel)
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.ZCohomology.GroupStructure using (-ₖ_)
    open import StemSeven.LineInversion

    module On (T : Pointed₀) (l : isOfHLevel 10 (typ (Ω T)))
      (period : (v : typ (Ω T)) → v ∙ (v ∙ v) ≡ refl) where
      L = typ (Ω T)
      private
        abstract
          trivial : (v : L) → v ≡ sym v → v ≡ refl
          trivial v e = rUnit v ∙ cong (v ∙_) (sym (rCancel v) ∙ cong (v ∙_) (sym e)) ∙ period v

      module Extend (b d : Axis) where
        private
          module B = Axis b
          module C = Axis d
          Y = typ B.A
          V = typ C.A

        abstract
          step : (h : X → Y → V → L) (p : (x : X) (z : V) → h x (pt B.A) z ≡ refl)
            (q : (x : X) (y : Y) → h x y (pt C.A) ≡ refl)
            (odd : (x : X) (y : Y) (z : V) → h (-ₖ x) (B.swap y) (C.swap z) ≡ sym (h x y z))
            (r : (t : Z) (y : Y) (z : V) → h (ι t) y z ≡ refl) →
            (x : X) (y : Y) (z : V) → h x y z ≡ refl
          step h p q odd r x y z = trivial (h x y z) (sym (even x y z) ∙ odd x y z)
            where
            module E = AxisOdd.On T l b d
            module M = E.Input h p q r
            module N = AxisOdd.On.Input T l d b (λ x z y → h x y z) q p (λ t z y → r t y z)
            square : (x : X) (y : Y) (z : V) → h (-ₖ x) y z ≡ h x y z
            square x y z = cong (λ k → fst (fst k y) z)
              (LineSquare.At.invariant _ M.short² M.H _ M.bottom x)
            even : (x : X) (y : Y) (z : V) → h (-ₖ x) (B.swap y) (C.swap z) ≡ h x y z
            even x y z = square x (B.swap y) (C.swap z) ∙ M.odd x y (C.swap z) ∙ cong sym (N.odd x z y)

private
  module TripleEven where
    -- Every reduced operation K(ℤ,2)³ → K(A,8), with 3A = 0, is
    -- invariant under simultaneous inversion. The odd difference is
    -- zero on three spheres for dimensional reasons. Extend one
    -- argument at a time using the even action on the quartic terms.
    open import Cubical.Foundations.GroupoidLaws using (symDistr; rUnit; lCancel)
    open import Cubical.Foundations.Path using (compPathl-cancel)
    import Cubical.HITs.PropositionalTruncation as PT
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.ZCohomology.GroupStructure using (-ₖ_; -ₖ^2)
    import SyntheticGeometry.Cellular.HomotopyDimension as Dim
    open import StemSeven.JamesDimension using (section-connectivity)
    open import StemSeven.LineInversion

    module On (T : Pointed₀) (c : isConnected 9 (typ (Ω T))) (l : isOfHLevel 10 (typ (Ω T)))
      (period : (p : typ (Ω T)) → p ∙ (p ∙ p) ≡ refl) where
      private
        L = typ (Ω T)
        module M = TripleOdd.On T l period
        module First = M.Extend classifying classifying
        module Second = M.Extend sphere classifying
        module Third = M.Extend sphere sphere

        abstract
          bottom : (g : Z → Z → Z → L) → PT.∥ ((x y z : Z) → g x y z ≡ refl) ∥₁
          bottom g = Dim.sphere 2 (λ x → (y z : Z) → P x y z)
            (λ x → section-connectivity 2 (Dim.sphere 2) 3 (λ y → (z : Z) → P x y z)
              (λ y → section-connectivity 2 (Dim.sphere 2) 5 (P x y)
                (λ z → isConnectedSubtr 7 1 (isConnectedPath 8 c _ _))))
            where
            P : Z → Z → Z → Type₀
            P x y z = g x y z ≡ refl

          vanish : (h : X → X → X → L)
            (a : (y z : X) → h o y z ≡ refl)
            (b : (x z : X) → h x o z ≡ refl)
            (d : (x y : X) → h x y o ≡ refl)
            (odd : (x y z : X) → h (-ₖ x) (-ₖ y) (-ₖ z) ≡ sym (h x y z)) →
            PT.∥ ((x y z : X) → h x y z ≡ refl) ∥₁
          vanish h a b d odd = PT.map (λ w → First.step h b d odd (λ s y z →
              Second.step (λ y s z → h (ι s) y z) a (λ y s → d (ι s) y) odd₂
                (λ t s z → Third.step (λ z s t → h (ι s) (ι t) z)
                  (λ z t → a (ι t) z) (λ z s → b (ι s) z)
                  odd₃ (λ u s t → w s t u) z s t) y s z))
            (bottom (λ s t u → h (ι s) (ι t) (ι u)))
            where
            odd₂ : (y : X) (s : Z) (z : X) → h (ι (ν s)) (-ₖ y) (-ₖ z) ≡ sym (h (ι s) y z)
            odd₂ y s z = cong (λ x → h x (-ₖ y) (-ₖ z)) (natural s) ∙ odd (ι s) y z
            odd₃ : (z : X) (s t : Z) → h (ι (ν s)) (ι (ν t)) (-ₖ z) ≡ sym (h (ι s) (ι t) z)
            odd₃ z s t = cong (λ y → h (ι (ν s)) y (-ₖ z)) (natural t) ∙ odd₂ (ι t) s z

          subtract : (u v : L) → u ≡ refl → v ≡ refl → sym u ∙ v ≡ refl
          subtract u v p q = cong₂ (λ (x y : L) → sym x ∙ y) p q ∙ lCancel refl

          recover : (u v : L) → sym u ∙ v ≡ refl → v ≡ u
          recover u v p = sym (compPathl-cancel u v) ∙ cong (u ∙_) p ∙ sym (rUnit u)

      abstract
        invariant : (h : X → X → X → L)
          (a : (y z : X) → h o y z ≡ refl)
          (b : (x z : X) → h x o z ≡ refl)
          (d : (x y : X) → h x y o ≡ refl) →
          PT.∥ ((x y z : X) → h (-ₖ x) (-ₖ y) (-ₖ z) ≡ h x y z) ∥₁
        invariant h a b d = PT.map (λ p x y z → recover (h x y z) (h (-ₖ x) (-ₖ y) (-ₖ z)) (p x y z))
          (vanish diff
            (λ y z → subtract _ _ (a y z) (a (-ₖ y) (-ₖ z)))
            (λ x z → subtract _ _ (b x z) (b (-ₖ x) (-ₖ z)))
            (λ x y → subtract _ _ (d x y) (d (-ₖ x) (-ₖ y))) odd)
          where
          diff : X → X → X → L
          diff x y z = sym (h x y z) ∙ h (-ₖ x) (-ₖ y) (-ₖ z)
          odd : (x y z : X) → diff (-ₖ x) (-ₖ y) (-ₖ z) ≡ sym (diff x y z)
          odd x y z = cong (sym (h (-ₖ x) (-ₖ y) (-ₖ z)) ∙_)
            (λ i → h (-ₖ^2 x i) (-ₖ^2 y i) (-ₖ^2 z i)) ∙ sym (symDistr (sym (h x y z)) (h (-ₖ x) (-ₖ y) (-ₖ z)))

-- The degree-eight coefficient group has exponent three.
-- Loop the connectivity proof for reduction twice.
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure using (_+ₖ_; -ₖ_)
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1; Kn≃ΩKn+1)
open import StemSeven.PowerCoefficients
open import StemSeven.TenCoefficient
open import StemSeven.EvenProduct using (connected₉)
open import StemSeven.OddPlane using (connected)
open import StemSeven.LineInversion using (X; o)

private
  abstract
    reduce₉ : isConnectedFun 10 (fst D₉.op)
    reduce₉ = subst (isConnectedFun 10) (funExt λ x → sym (D₉.loop x))
      (isConnectedComp (fst (Ω→ D₁₀.op)) (Kn→ΩKn+1 9) 10
        (isConnectedΩ→ 10 D₁₀.op reduction₁₀)
        (isEquiv→isConnected _ (snd (Kn≃ΩKn+1 {n = 9})) 10))

    reduce₈ : isConnectedFun 9 (fst D₈.op)
    reduce₈ = subst (isConnectedFun 9) (funExt λ x → sym (D₈.loop x))
      (isConnectedComp (fst (Ω→ D₉.op)) (Kn→ΩKn+1 8) 9
        (isConnectedΩ→ 9 D₉.op reduce₉)
        (isEquiv→isConnected _ (snd (Kn≃ΩKn+1 {n = 8})) 9))

    l₈ : isOfHLevel 10 (typ T₈)
    l₈ = isOfHLevelPath' 10 l₉ refl refl

    exponent-of : (T : Pointed₀) (l : isOfHLevel 10 (typ (Ω T))) (d : coHomK 8 → typ (Ω T))
      → isConnectedFun 9 d → ((x y : coHomK 8) → d (x +ₖ y) ≡ d x ∙ d y)
      → ((x : coHomK 8) → d (x +ₖ (x +ₖ x)) ≡ refl)
      → (p : typ (Ω T)) → p ∙ (p ∙ p) ≡ refl
    exponent-of T l d red add three = Iso.inv (elim.isIsoPrecompose d 9
      (λ p → (p ∙ (p ∙ p) ≡ refl) , isOfHLevelPath' 9 l _ _) red)
      (λ x → sym (add x (x +ₖ x) ∙ cong (d x ∙_) (add x x)) ∙ three x)

abstract
  period : (p : typ T₈) → p ∙ (p ∙ p) ≡ refl
  period = exponent-of T₉ l₈ (fst D₈.op) reduce₈ D₈.add D₈.three

Invariant : typ T₁₀ → Type₀
Invariant t = (h : X → X → X → refl {x = t} ≡ refl)
  (a : (y z : X) → h o y z ≡ refl)
  (b : (x z : X) → h x o z ≡ refl)
  (d : (x y : X) → h x y o ≡ refl) →
  PT.∥ ((x y z : X) → h (-ₖ x) (-ₖ y) (-ₖ z) ≡ h x y z) ∥₁

private
  abstract
    move : (T : Pointed₀) (c : isConnected 2 (typ T)) (F : typ T → Type₀)
      (p : (x : typ T) → isProp (F x)) → F (pt T) → (x : typ T) → F x
    move T c F p u x = Tr.rec (p x) (λ q → subst F q u)
      (fst (isConnectedPath 1 c (pt T) x))

    prop : (x : typ T₁₀) → isProp (Invariant x)
    prop x = isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → isPropΠ λ _ → PT.squash₁

    base : Invariant refl
    base = TripleEven.On.invariant T₉ (isConnectedPath 9 connected₉ refl refl) l₈ period

abstract
  invariant : (t : typ T₁₀) → Invariant t
  invariant = move T₁₀ (isConnectedSubtr 2 9
    (isConnectedPath 11 (isConnectedPath 12 connected refl refl) refl refl)) Invariant prop base
