{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.BoundaryDetection where

private
  module TripleJoinNormal where
    -- Read a triple join as a reduced function of three variables.
    -- The inner loops are moved to the outer base value, so that their
    -- basepoint does not vary with the third argument.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.GroupoidLaws using (lCancel; lUnit)
    open import Cubical.Foundations.Path using (compPathl-cancel; compPath→Square)
    import Cubical.HITs.Join as J
    open import StemSeven.JoinNormal using (module Norm)

    module In (U : Type₀) (o : U) (f : U → U) where
      W = J.join U U
      V = J.join W U
      w₀ : W
      w₀ = J.inr o
      act = J.join→ f f

      module At (Y : Type₀) (a : V → Y) where
        module A = Norm W U w₀ o Y a
        L = A.z ≡ A.z
        g : U → W → L
        g z w = A.H w z
        module B (z : U) = Norm U U o o L (g z)

        p : (z : U) → g z w₀ ≡ refl
        p = A.left
        M : U → U → U → (refl {x = A.z} ≡ refl)
        M x y z = sym (p z) ∙ B.H z x y ∙ p z
        private
          zero : (x y z : U) → B.H z x y ≡ refl → M x y z ≡ refl
          zero x y z q = cong (sym (p z) ∙_) (cong (_∙ p z) q ∙ sym (lUnit (p z))) ∙ lCancel (p z)

          null : (a : W → L) → ((w : W) → a w ≡ refl) → (x y : U) → Norm.H U U o o L a x y ≡ refl
          null a e x y = subst (λ b → Norm.H U U o o L b x y ≡ refl)
            (sym (funExt e)) (Norm.left U U o o L (λ _ → refl) y)
        abstract
          left : (y z : U) → M o y z ≡ refl
          left y z = zero o y z (B.left z y)
          middle : (x z : U) → M x o z ≡ refl
          middle x z = zero x o z (B.right z x)
          right : (x y : U) → M x y o ≡ refl
          right x y = zero x y o (null (g o) A.right x y)

        private
          b : U → W → L
          b z (J.inl _) = refl
          b z (J.inr _) = refl
          b z (J.push x y i) = M x y z i
          move : (z : U) → (w : W) → B.b z w ≡ b z w
          move z (J.inl _) = p z
          move z (J.inr _) = p z
          move z (J.push x y i) = compPath→Square {p = B.H z x y} {q = M x y z} {r = p z} {s = p z}
            (sym (compPathl-cancel (p z) (B.H z x y ∙ p z))) i
          agree : (z : U) → (w : W) → g z w ≡ b z w
          agree z w = B.ab z w ∙ move z w

        abstract
          compare : ((x y z : U) → M (f x) (f y) (f z) ≡ M x y z) →
            (t : V) → a (J.join→ act f t) ≡ a t
          compare h = A.compare act f λ w z → agree (f z) (act w) ∙ bb z w ∙ sym (agree z w)
            where
            bb : (z : U) (w : W) → b (f z) (act w) ≡ b z w
            bb z (J.inl _) = refl
            bb z (J.inr _) = refl
            bb z (J.push x y i) j = h x y z j i

private
  module TripleJoin where
    -- Negation on each of the three projective coordinates preserves
    -- the obstruction. Use the first loop comparison to convert to
    -- three degree-two inputs, then compare the normalized joins.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel; lCancel)
    open import Cubical.Foundations.Path using (compPathr-cancel; compPathl-cancel; compPath→Square; Square→compPath)
    import Cubical.HITs.PropositionalTruncation as PT
    import Cubical.HITs.Join as Jn
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; -ₖ_; rCancelₖ; rUnitₖ; lUnitₖ; ∙≡+₂; rCancel≡refl)
    open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1; Kn≃ΩKn+1; Kn→ΩKn+10ₖ; Kn→ΩKn+1-hom)

    open import StemSeven.PowerCoefficients using (T₁₀)

    import StemSeven.TripleCoefficient as C

    private
      K = coHomK-ptd 3
      A = typ (Ω K)
      X = coHomK 2
      o = 0ₖ 2
      τ : A → A
      τ p = cong (-ₖ_ {n = 3}) p

      abstract
        inverse : {T : Type₀} {t : T} (p q : t ≡ t) → p ∙ q ≡ refl → q ≡ sym p
        inverse p q e = sym (compPathl-cancel (sym p) q) ∙ cong (sym p ∙_) e ∙ sym (rUnit _)

        inverted : (p : A) → τ p ≡ sym p
        inverted p = inverse p (τ p) (∙≡+₂ 1 p (τ p) ∙ rUnit _
          ∙ cong ((cong₂ _+ₖ_ p (τ p)) ∙_) (sym (rCancel≡refl 1))
          ∙ Square→compPath {p = cong₂ _+ₖ_ p (τ p)} {q = refl} {r = b} {s = b}
             (λ i j → rCancelₖ 3 (p i) j)
          ∙ cong (_∙ refl) (rCancel≡refl 1) ∙ sym (rUnit refl))
          where
          b : A
          b = rCancelₖ 3 (0ₖ 3)

      j = Kn→ΩKn+1 2
      abstract
        reverse : (x : X) → j (-ₖ x) ≡ sym (j x)
        reverse x = inverse (j x) (j (-ₖ x)) (sym (Kn→ΩKn+1-hom 2 x (-ₖ x))
          ∙ cong j (rCancelₖ 2 x) ∙ Kn→ΩKn+10ₖ 2)

      W = Jn.join A A
      abstract
        swap : (x : X) → τ (j x) ≡ j (-ₖ x)
        swap x = inverted (j x) ∙ sym (reverse x)

      module R = TripleJoinNormal.In A refl τ
      e = Kn≃ΩKn+1 {n = 2}

      module Compare (t : typ T₁₀) (m : A → A → A → refl {x = t} ≡ refl)
        (left : (y z : A) → m refl y z ≡ refl)
        (middle : (x z : A) → m x refl z ≡ refl)
        (right : (x y : A) → m x y refl ≡ refl) where

        H : X → X → X → refl {x = t} ≡ refl
        H x y z = m (j x) (j y) (j z)

        Invariant : Type₀
        Invariant = (x y z : X) → H (-ₖ x) (-ₖ y) (-ₖ z) ≡ H x y z
        E : A → A → A → Type₀
        E x y z = m (τ x) (τ y) (τ z) ≡ m x y z

        abstract
          run : PT.∥ Invariant ∥₁
          run = C.invariant t H
            (λ y z → cong (λ x → m x (j y) (j z)) (Kn→ΩKn+10ₖ 2) ∙ left (j y) (j z))
            (λ x z → cong (λ y → m (j x) y (j z)) (Kn→ΩKn+10ₖ 2) ∙ middle (j x) (j z))
            (λ x y → cong (m (j x) (j y)) (Kn→ΩKn+10ₖ 2) ∙ right (j x) (j y))

          project : Invariant → (x y z : X) → E (j x) (j y) (j z)
          project h x y z = (λ i → m (swap x i) (swap y i) (swap z i)) ∙ h x y z

          move : Invariant → (x y z : A) → E x y z
          move h x y z = subst (E x y) (secEq e z) (subst2 (λ u v → E u v (j (invEq e z)))
            (secEq e x) (secEq e y) (project h (invEq e x) (invEq e y) (invEq e z)))

    abstract
      invariant : (a : Jn.join W A → typ T₁₀) →
        PT.∥ ((w : Jn.join W A) → a (Jn.join→ (Jn.join→ τ τ) τ w) ≡ a w) ∥₁
      invariant a = PT.map (λ p → D.compare (F.move p)) F.run
        where
        module D = R.At (typ T₁₀) a
        module F = Compare D.A.z D.M D.left D.middle D.right

private
  module LowPlane where
    -- The loop of a degree-eleven class vanishes, and every map on
    -- the second attaching join is constant in this degree.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; rCancel; lCancel)
    open import Cubical.Foundations.Path using (compPathr-cancel; compPathl-cancel; compPath→Square; Square→compPath)
    import Cubical.HITs.PropositionalTruncation as PT
    import Cubical.HITs.Join as Jn
    open import Cubical.Homotopy.Connected
    open import Cubical.Homotopy.Loopspace using (Ω)
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_; -ₖ_; rCancelₖ; rUnitₖ; lUnitₖ; ∙≡+₂; rCancel≡refl)
    open import Cubical.ZCohomology.Properties using (Kn→ΩKn+1; Kn≃ΩKn+1; Kn→ΩKn+10ₖ; Kn→ΩKn+1-hom)

    import Cubical.HITs.Truncation as Tr
    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.GroupoidLaws using (cong-∙)
    open import StemSeven.CoefficientSphere using (Constant)
    open import StemSeven.OddPlane using (connected; trivial-at; reduce₁₁)
    open import StemSeven.PowerCoefficients
    open import StemSeven.JoinNormal using (module Norm)
    import StemSeven.PrimitiveTen as Ten
    import StemSeven.EvenProduct as Nine
    import StemSeven.ProjectiveNull as N

    K = coHomK-ptd 3
    A = typ (Ω K)
    X = coHomK 2
    o = 0ₖ 2
    τ : A → A
    τ p = cong (-ₖ_ {n = 3}) p

    abstract
      inverse : {T : Type₀} {t : T} (p q : t ≡ t) → p ∙ q ≡ refl → q ≡ sym p
      inverse p q e = sym (compPathl-cancel (sym p) q) ∙ cong (sym p ∙_) e ∙ sym (rUnit _)

      inverted : (p : A) → τ p ≡ sym p
      inverted p = inverse p (τ p) (∙≡+₂ 1 p (τ p) ∙ rUnit _
        ∙ cong ((cong₂ _+ₖ_ p (τ p)) ∙_) (sym (rCancel≡refl 1))
        ∙ Square→compPath {p = cong₂ _+ₖ_ p (τ p)} {q = refl} {r = b} {s = b}
           (λ i j → rCancelₖ 3 (p i) j)
        ∙ cong (_∙ refl) (rCancel≡refl 1) ∙ sym (rUnit refl))
        where
        b : A
        b = rCancelₖ 3 (0ₖ 3)

    j = Kn→ΩKn+1 2
    abstract
      reverse : (x : X) → j (-ₖ x) ≡ sym (j x)
      reverse x = inverse (j x) (j (-ₖ x)) (sym (Kn→ΩKn+1-hom 2 x (-ₖ x))
        ∙ cong j (rCancelₖ 2 x) ∙ Kn→ΩKn+10ₖ 2)

    W = Jn.join A A
    abstract
      swap : (x : X) → τ (j x) ≡ j (-ₖ x)
      swap x = inverted (j x) ∙ sym (reverse x)

      conn : isConnected 12 (typ T₁₁)
      conn = isConnectedPath 12 connected refl refl

      kill-three : (T : Pointed₀) (l : isOfHLevel 13 (typ (Ω T))) (d : coHomK 11 → typ (Ω T))
        → isConnectedFun 12 d → ((x y : coHomK 11) → d (x +ₖ y) ≡ d x ∙ d y)
        → ((x : coHomK 11) → d (x +ₖ (x +ₖ x)) ≡ refl)
        → (p : typ (Ω T)) → p ∙ (p ∙ p) ≡ refl
      kill-three T l d red add three = Iso.inv (elim.isIsoPrecompose d 12
        (λ p → (p ∙ (p ∙ p) ≡ refl) , isOfHLevelPath' 12 l _ _) red)
        (λ x → sym (add x (x +ₖ x) ∙ cong (d x ∙_) (add x x)) ∙ three x)

      period : (p : typ T₁₁) → p ∙ (p ∙ p) ≡ refl
      period = kill-three T₁₂ l₁₁ (fst D₁₁.op) reduce₁₁ D₁₁.add D₁₁.three

      trivial : (p : typ T₁₁) → p ≡ sym p → p ≡ refl
      trivial = trivial-at T₁₂ period

    module Generic (V : Pointed₀) (c : isConnected 12 (typ V))
      (ten : (u : X → typ (Ω V)) → ((x z : X) → u (x +ₖ z) ≡ u x ∙ u z) →
        PT.∥ ((x : X) → u x ≡ refl) ∥₁)
      (nine : (h : X → X → typ (Ω (Ω V))) → PT.∥ ((x y : X) → h x y ≡ h o o) ∥₁) where
      Null : Type₀ → Type₀
      Null L = (a : W → L) → PT.∥ Constant a ∥₁

      private
        Pair : typ (Ω V) → Type₀
        Pair z = (h : X → X → z ≡ z) → PT.∥ ((x y : X) → h x y ≡ h o o) ∥₁
        van : (z : typ (Ω V)) → Pair z
        van z = Tr.rec (isPropΠ λ _ → PT.squash₁) (λ p → subst Pair p nine)
          (fst (isConnectedPath 1 (isConnectedSubtr 2 9 (isConnectedPath 11 c (pt V) (pt V))) refl z))

        module Second (a : W → typ (Ω V)) where
          module M = Norm A A refl refl (typ (Ω V)) a
          open M
          e = Kn≃ΩKn+1 {n = 2}
          abstract
            result : PT.∥ Constant a ∥₁
            result = PT.map (λ h → constant λ x y → cong₂ H (sym (secEq e x)) (sym (secEq e y))
              ∙ h (invEq e x) (invEq e y) ∙ cong (λ u → H u (j o)) (Kn→ΩKn+10ₖ 2) ∙ left (j o))
              (van z (λ u v → H (j u) (j v)))

        First : typ V → Type₀
        First y = (u : X → y ≡ y) → ((x z : X) → u (x +ₖ z) ≡ u x ∙ u z) →
          PT.∥ ((x : X) → u x ≡ refl) ∥₁

      module On (f : coHomK 3 → typ V) (p : f (0ₖ 3) ≡ pt V) where
        module F = N.On K f (pt V)
        y = f (0ₖ 3)
        private
          u : X → y ≡ y
          u x = cong f (j x)
          abstract
            loops : PT.∥ ((x : X) → u x ≡ refl) ∥₁
            loops = subst First (sym p) ten u
              (λ x z → cong (cong f) (Kn→ΩKn+1-hom 2 x z) ∙ cong-∙ f (j x) (j z))

            first : PT.∥ F.At 1 ∥₁
            first = PT.map (λ h → F.extend 0 (F.begin p)
              (sym (refl {x = y}) ∙ p , λ t → cong (λ a → sym a ∙ p)
                (cong (cong f) (sym (secEq (Kn≃ΩKn+1 {n = 2}) t))
                  ∙ h (invEq (Kn≃ΩKn+1 {n = 2}) t)))) loops

        abstract
          plane : PT.∥ F.At 2 ∥₁
          plane = PT.rec PT.squash₁ (λ h → PT.map (F.extend 1 h)
            (subst (λ t → Null (t ≡ pt V)) (sym p) Second.result (F.obstruction 1 h))) first

    module Model = Generic T₁₁ conn Ten.vanish Nine.vanish
    open Model public using (module On)

private
  module OddLow where
    -- Three projective stages suffice for degree eleven. On the
    -- last stage use inversion, so we do not need a chosen nullhomotopy
    -- invariant under the involution.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.HLevels
    import Cubical.HITs.PropositionalTruncation as PT
    import Cubical.HITs.Join as Jn
    open import Cubical.Homotopy.Connected
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure using (0ₖ; -ₖ_)
    open import Cubical.ZCohomology.Properties using (isConnectedKn)
    open import HopfInvariantOne.Geometry.GaneaJoinConnectivity using (connected-join)
    import StemSeven.CompareProjective as C
    import StemSeven.ProjectiveNull as N
    open LowPlane
    open import StemSeven.PowerCoefficients
    open import StemSeven.OddPlane using (Low)

    V = Jn.join W A
    act : V → V
    act = Jn.join→ (Jn.join→ τ τ) τ
    Invariant : Type₀ → Type₀
    Invariant L = (a : V → L) → PT.∥ ((t : V) → a (act t) ≡ a t) ∥₁

    private
      ca : isConnected 3 A
      ca = isConnectedPath 3 (isConnectedKn 2) (0ₖ 3) (0ₖ 3)

      top : isConnected 12 (Jn.join V A)
      top = connected-join 9 3 (connected-join 6 3 (connected-join 3 3 ca ca) ca) ca

      module Step (Y : Type₀) (c : Y) (triv : Y → Type₀) (solve : (x : Y) → triv x → x ≡ c)
        (f : coHomK 3 → Y) (p : f (0ₖ 3) ≡ c)
        (odd : (x : coHomK 3) → f x ≡ f (-ₖ x) → triv (f x))
        (inv : Invariant (c ≡ c)) (l : isOfHLevel 13 Y) where
        module F = N.On K f c
        module P = F.P
        g : coHomK 3 → Y
        g x = f (-ₖ x)
        module D = C.On K f g
        abstract
          next : F.At 2 → PT.∥ F.At 3 ∥₁
          next h = PT.map (λ e w → solve (f (fst w)) (odd (fst w)
            (D.compare 2 c p p h k (λ t → cong (sym p ∙_) (sym (e t))) w)))
            (subst (λ y → Invariant (y ≡ c)) (sym p) inv (F.obstruction 2 h))
            where
            k : (w : P.HP 2) → g (fst w) ≡ c
            k (x , t) = h ((-ₖ x) , Jn.join→
              (Jn.join→ (cong (-ₖ_ {n = 3})) (cong (-ₖ_ {n = 3}))) (cong (-ₖ_ {n = 3})) t)

          finish : PT.∥ F.At 2 ∥₁ → PT.∥ ((x : coHomK 3) → f x ≡ f (0ₖ 3)) ∥₁
          finish plane = PT.map (λ h x → F.finish 3 12 top (isConnectedSubtr 2 2 (isConnectedKn 2))
            (isOfHLevelPath' 12 l (f (0ₖ 3)) c) h x ∙ sym p) (PT.rec PT.squash₁ next plane)

    abstract
      low : Invariant (typ T₁₀) → Low
      low inv f odd = Step.finish (typ T₁₁) refl (λ y → y ≡ sym y) trivial f p
        (λ x e → e ∙ odd x) inv l₁₁ (On.plane f p)
        where
        p : f (0ₖ 3) ≡ refl
        p = trivial (f (0ₖ 3)) (odd (0ₖ 3))

-- All low-dimensional odd vanishing conditions are discharged.
-- It remains to detect one composite, with any admissible power.
open import StemSeven.OddPlane using (Low)
open import StemSeven.JamesThirdCell using (Nonzero)

import StemSeven.OddTest as P
open import StemSeven.ReducedPower using (ThreeLaw)

Test = P.Test
abstract
  low : Low
  low = OddLow.low TripleJoin.invariant

  detect : Test → Nonzero
  detect = P.nonzero low

  uniform : ((h : ThreeLaw) → P.On.Live h) → Nonzero
  uniform = P.uniform low
