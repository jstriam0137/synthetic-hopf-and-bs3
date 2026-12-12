{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.RimRunZero where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.RingStructure.CupProduct
import JamesRimPrimaryLift as J

private
  module RimRunPair where
    -- Extension of any sufficiently connected relation satisfied by two
    -- spherical classes from S² × S² to the entire second James stage.
    open import Cubical.Foundations.Equiv
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
    open import Cubical.HITs.Wedge.Base using (⋁↪; fold⋁)
    open import Cubical.HITs.Truncation using (∣_∣ₕ)
    import Cubical.HITs.PropositionalTruncation as PT
    import Cubical.HITs.James.Base as Wd
    import Cubical.HITs.James.Inductive.Base as Iw
    open import Cubical.Homotopy.Connected
    open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
    open import JamesLowDimension
    open import TwoSphereWedgeSections renaming (wedge-sections to dim-wedge)
    import JamesThreeLetterProduct as T
    import RelativeMixedCup as M
    import JamesQuadraticCollapse as Q

    open import Cubical.Foundations.Isomorphism using (Iso)
    open import Cubical.Foundations.GroupoidLaws using (cong₂Funct; rUnit)
    open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.Data.Sum.Base using (inl; inr; _⊎_)
    open import Cubical.HITs.Susp using (north; south; merid)
    open import Cubical.ZCohomology.Properties using (isConnectedKn)
    open import Cubical.ZCohomology.RingStructure.RingLaws
    open import Cubical.ZCohomology.RingStructure.GradedCommutativity
    Relation = coHomK 2 → coHomK 4 → Type₀
    u : S₊ 2 → coHomK 2
    u = ∣_∣ₕ
    Spherical : Relation → Type₀
    Spherical R = (x y : S₊ 2) → R (u x +ₖ u y) (u x ⌣ₖ u y)
    Connected : Relation → Type₀
    Connected R = (x : coHomK 2) (y : coHomK 4) → isConnected 4 (R x y)

    private
      V = P.Pushout (⋁↪ {A = X} {B = X}) fold⋁
      two : typ X → typ X → Stage.𝕁 2
      two b c = b Iw.∷ (c Iw.∷ Iw.[])
      chart = Stage.𝕁₂≃P[X×X←X⋁X→X]
      read₂ : Stage.𝕁 2 → Wd.James X
      read₂ w = T.as-words (Iw.incl w)
      two-read : (x y : typ X) → read₂ (two x y) ≡ x Wd.∷ y Wd.∷ Wd.[]
      two-read x y = cong T.as-words (Iw.unit (two x y))
        ∙ T.three-letters-agree (ptSn 2 , x , y) ∙ sym (Wd.unit (x Wd.∷ y Wd.∷ Wd.[]))
      singleQ : (x : typ X) → T.quadratic (x Wd.∷ Wd.[]) ≡ 0ₖ 4
      singleQ x = rUnitₖ 4 _ ∙ ⌣ₖ-0ₖ 2 2 (u x)
      doubleQ : (x y : typ X) → T.quadratic (x Wd.∷ y Wd.∷ Wd.[]) ≡ u x ⌣ₖ u y
      doubleQ x y = cong₂ _+ₖ_ (cong (u x ⌣ₖ_) (rUnitₖ 2 _)) (singleQ y) ∙ rUnitₖ 4 _
      doubleL : (x y : typ X) → T.linear (x Wd.∷ y Wd.∷ Wd.[]) ≡ u x +ₖ u y
      doubleL x y = cong (u x +ₖ_) (rUnitₖ 2 _)

    module Extend (R : Relation) (conn : Connected R) (pair : Spherical R) where
      private
        fibre : Stage.𝕁 2 → Type₀
        fibre w = R (T.linear (read₂ w)) (T.quadratic (read₂ w))
        H : V → Type₀
        H t = fibre (invEq chart t)
        low : (t : V) → isConnected 4 (H t)
        low t = conn _ _
        letters : (x y : typ X) → fibre (two x y)
        letters x y = transport (sym (cong₂ R
          (cong T.linear (two-read x y) ∙ doubleL x y)
          (cong T.quadratic (two-read x y) ∙ doubleQ x y))) (pair x y)
        left : (p : typ X × typ X) → H (P.inl p)
        left (x , y) = subst fibre (sym (retEq chart (two x y))) (letters x y)
        glue : ((x : typ X) → H (P.inr x)) → PT.∥ ((w : Stage.𝕁 2) → fibre w) ∥₁
        glue right = PT.map (λ h w → subst fibre (retEq chart w) (assemble h (fst chart w)))
          (dim-wedge seams (λ w → isConnectedPathP 3 (low (P.inr (fold⋁ w))) _ _))
          where
          seams : W → Type₀
          seams w = PathP (λ i → H (P.push w i)) (left (⋁↪ w)) (right (fold⋁ w))
          assemble : ((w : W) → seams w) → (t : V) → H t
          assemble h (P.inl p) = left p
          assemble h (P.inr x) = right x
          assemble h (P.push w i) = h w i
      section : PT.∥ ((c : typ J.stage) → R (M.linear c) (Q.quadratic₂ c)) ∥₁
      section = PT.map (λ f c → f (fst J.J₂.C≃J₂ c)) (PT.rec PT.squash₁ glue
        (dim-sphere (λ x → H (P.inr x)) (λ x → isConnectedSubtr 3 1 (low (P.inr x)))))

    private
      S = S₊ 2
      sq : (x : S) → (u x ⌣ₖ u x) ≡ 0ₖ 4
      sq north = refl
      sq south = refl
      sq (merid a i) k = (cong₂Funct (_⌣ₖ_ {n = 2} {m = 2})
        (cong u (merid a)) (cong u (merid a))
        ∙ sym (rUnit (λ j → u (merid a j) ⌣ₖ u north))
        ∙ (λ t j → ⌣ₖ-0ₖ 2 2 (u (merid a j)) t)) k i

      commute : (x y : coHomK 2) → x ⌣ₖ y ≡ y ⌣ₖ x
      commute x y = gradedComm'-⌣ₖ 2 2 x y ∙ -ₖ'-gen-inl-left 2 2 tt (inl tt) _
        ∙ cong (λ p → subst coHomK p (y ⌣ₖ x)) (isSetℕ _ _ (PlusBis.+'-comm 2 2) refl)
        ∙ transportRefl _

    pair-square : (a b : S) →
      (u a +ₖ u b) ⌣ₖ (u a +ₖ u b) ≡ (u a ⌣ₖ u b) +ₖ (u a ⌣ₖ u b)
    pair-square a b = rightDistr-⌣ₖ 2 2 x y (x +ₖ y) ∙ cong₂ _+ₖ_
      (leftDistr-⌣ₖ 2 2 x x y ∙ cong (_+ₖ (x ⌣ₖ y)) (sq a) ∙ lUnitₖ 4 _)
      (leftDistr-⌣ₖ 2 2 y x y ∙ cong₂ _+ₖ_ (commute y x) (sq b) ∙ rUnitₖ 4 _)
      where
      x = u a
      y = u b

    private
      R : Relation
      R a b = a ⌣ₖ a ≡ b +ₖ b
      connected : Connected R
      connected a b = isConnectedPath 4 (isConnectedKn 3) _ _
      module E = Extend R connected pair-square

    a : coHom 2 (typ J.stage)
    a = ST.∣ M.linear ∣₂
    b : coHom 4 (typ J.stage)
    b = ST.∣ Q.quadratic₂ ∣₂
    c : coHom 4 (typ J.stage)
    c = ST.∣ (λ w → ∣ fst J.collapse w ∣ₕ) ∣₂

    abstract
      square : a ⌣ a ≡ b +ₕ b
      square = Iso.inv ST.PathIdTrunc₀Iso (PT.map funExt E.section)

      sign : (b ≡ c) ⊎ (b ≡ -ₕ c)
      sign = Q.collapse-calibration

      mixed : a ⌣ c ≡ 0ₕ 6
      mixed = Iso.inv ST.PathIdTrunc₀Iso (PT.map funExt M.trivialization)

private
  module RimRunCone where
    -- Adding an eight-cell preserves H², H⁴ and H⁶. The quadratic
    -- generator b extends and satisfies 2 b² = 0 by associativity.
    open import Cubical.Foundations.Equiv using (invEq; retEq)
    open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
    open import Cubical.Foundations.HLevels using (isOfHLevel)
    open import Cubical.Data.Nat using (ℕ; _+_; isSetℕ; module PlusBis)
    open import Cubical.Data.Sum.Base using (inl; inr; _⊎_)
    open import Cubical.Data.Unit using (tt)
    open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
    import Cubical.HITs.Truncation as Tr
    import Cubical.HITs.PropositionalTruncation as T
    open import Cubical.Homotopy.Connected
    open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
    open import Cubical.ZCohomology.Properties using (isConnectedKn)
    open import Cubical.ZCohomology.RingStructure.RingLaws
    open import Cubical.Homotopy.HopfInvariant.Base using (Hopfα)
    open import JamesLowDimension using (dim-stage₂)

    stage = typ J.stage
    private e = J.J₂.C≃J₂

    private
      abstract
        small : (k : ℕ) → isConnected 6 (coHomK k) → (x : coHom k stage) → x ≡ 0ₕ k
        small k conn = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          Iso.inv ST.PathIdTrunc₀Iso (T.map (λ h → funExt λ x →
            cong f (sym (retEq e x)) ∙ h (fst e x))
            (dim-stage₂ (λ w → f (invEq e w) ≡ 0ₖ k)
              (λ w → isConnectedPath 5 conn _ _)))

        natural : {A B : Type₀} (f : A → B) (u : coHom 2 B) →
          coHomFun 4 f (u ⌣ u) ≡ coHomFun 2 f u ⌣ coHomFun 2 f u
        natural f = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

        relation : {A : Type₀} (a : coHom 2 A) (b : coHom 4 A) → a ⌣ a ≡ b +ₕ b →
          a ⌣ b ≡ 0ₕ 6 → (b ⌣ b) +ₕ (b ⌣ b) ≡ 0ₕ 8
        relation {A} a b square mixed = sym (rightDistr-⌣ 4 4 b b b)
          ∙ cong (_⌣ b) (sym square) ∙ sym reassoc
          ∙ cong (a ⌣_) mixed ∙ 0⌣ 2 6 a
          where
          reassoc : a ⌣ (a ⌣ b) ≡ (a ⌣ a) ⌣ b
          reassoc = assoc-⌣ 2 2 4 a a b
            ∙ cong (λ p → subst (λ k → coHom k A) p ((a ⌣ a) ⌣ b))
               (isSetℕ _ _ (sym (PlusBis.+'-assoc 2 2 4)) refl) ∙ transportRefl _

    abstract
      no-seven : (x : coHom 7 stage) → x ≡ 0ₕ 7
      no-seven = small 7 (isConnectedSubtr 6 2 (isConnectedKn 6))

    module On (x : S₊∙ 7 →∙ J.stage) where
      f = J.collapse ∘∙ x
      Source = P.cofib (fst x)
      Target = P.cofib (fst f)
      p : Source → Target
      p (P.inl _) = P.inl tt
      p (P.inr w) = P.inr (fst J.collapse w)
      p (P.push y i) = P.push y i

      α = Hopfα 2 f
      y = coHomFun 4 p α
      private
        i : stage → Source
        i = P.inr
        conn : isConnectedFun 8 i
        conn = inrConnected 8 (λ _ → tt) (fst x) (isConnected→isConnectedFun 8 (sphereConnected 7))
        pull : (k : ℕ) → isOfHLevel (2 + k) (coHomK k) → isConnectedFun (2 + k) i →
          Iso (coHom k Source) (coHom k stage)
        pull k h c = ST.setTruncIso (elim.isIsoPrecompose i (2 + k) (λ _ → coHomK k , h) c)

        e₂ = pull 2 (Tr.isOfHLevelTrunc 4) (isConnectedFunSubtr 4 4 i conn)
        e₄ = pull 4 (Tr.isOfHLevelTrunc 6) (isConnectedFunSubtr 6 2 i conn)
        e₆ = pull 6 (Tr.isOfHLevelTrunc 8) conn
        a = Iso.inv e₂ RimRunPair.a
        b = Iso.inv e₄ RimRunPair.b
        r = coHomMorph 4 i
        open IsGroupHom
        abstract
          square : a ⌣ a ≡ b +ₕ b
          square = isoFunInjective e₄ _ _ (natural i a
            ∙ cong (λ z → z ⌣ z) (Iso.sec e₂ RimRunPair.a) ∙ RimRunPair.square
            ∙ sym (pres· (snd r) b b ∙ cong (λ z → z +ₕ z) (Iso.sec e₄ RimRunPair.b)))

          mixed : a ⌣ b ≡ 0ₕ 6
          mixed = isoFunInjective e₆ _ _
            (small 6 (isConnectedSubtr 6 1 (isConnectedKn 5)) (Iso.fun e₆ (a ⌣ b)))

          restrict : Iso.fun e₄ y ≡ RimRunPair.c
          restrict = refl

          calibrated : (RimRunPair.b ≡ RimRunPair.c) ⊎ (RimRunPair.b ≡ -ₕ RimRunPair.c) → b ⌣ b ≡ y ⌣ y
          calibrated (inl h) = cong (λ z → z ⌣ z)
            (isoFunInjective e₄ b y (Iso.sec e₄ RimRunPair.b ∙ h ∙ sym restrict))
          calibrated (inr h) = cong (λ z → z ⌣ z)
            (isoFunInjective e₄ b (-ₕ y) (Iso.sec e₄ RimRunPair.b ∙ h
              ∙ sym (presinv (snd r) y ∙ cong -ₕ_ restrict))) ∙ -ₕDistₗᵣ 4 4 y y

      abstract
        twice : (y ⌣ y) +ₕ (y ⌣ y) ≡ 0ₕ 8
        twice = cong (λ z → z +ₕ z) (sym (calibrated RimRunPair.sign)) ∙ relation a b square mixed

-- A seven-sphere mapping into J₂(S²) has collapse of Hopf invariant zero.
-- The collapse comparison of cones is injective on the top cohomology
-- because both Mayer–Vietoris boundaries come from the same S⁷.
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt; Unit)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Int using (ℤ; pos; _+_; abs; ·DistL+; ·lCancel; isSetℤ)
open import Cubical.Data.Nat using (isSetℕ; snotz)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms
open import Cubical.ZCohomology.MayerVietorisUnreduced using (module MV)
open import Cubical.ZCohomology.Groups.Unit using (isContrHⁿ-Unit)
open import Cubical.Homotopy.HopfInvariant.Base using (HopfInvariant; SphereHopfCohomIso; Hopfβ-Iso)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Homotopy.Group.Base
open RimRunCone using (module On; no-seven)

private
  open IsGroupHom
  cancel : (z : ℤ) → z + z ≡ pos 0 → z ≡ pos 0
  cancel z h = ·lCancel (pos 2) z (pos 0) (·DistL+ (pos 1) (pos 1) z ∙ h)
    (λ p → snotz (cong abs p))

  module At (x : S₊∙ 7 →∙ J.stage) where
    open On x
    module M = MV Unit _ _ (λ _ → tt) (fst x)
    e = fst (SphereHopfCohomIso 2 f)
    pull = coHomMorph 8 p
    degree = Hopfβ-Iso 2 f
    value = Iso.fun (fst degree)

    abstract
      d-mono : isInjective (M.d 7)
      d-mono a h = T.rec (ST.squash₂ _ _) (λ { ((u , v) , r) →
        sym r ∙ cong (fst (M.Δ 7)) (≡-× (isContr→isProp (isContrHⁿ-Unit 6) u (0ₕ 7))
          (no-seven v)) ∙ pres1 (snd (M.Δ 7)) }) (M.Ker-d⊂Im-Δ 7 a h)

      natural : (a : coHom 7 (S₊ 7)) → fst pull (fst e a) ≡ fst (M.d 7) a
      natural = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂
        (funExt λ { (P.inl tt) → refl ; (P.inr u) → refl ; (P.push s i) → refl })

      inject : isInjective pull
      inject a h = sym (secEq e a) ∙ cong (fst e)
        (d-mono (invEq e a) (sym (natural (invEq e a)) ∙ cong (fst pull) (secEq e a) ∙ h))
        ∙ pres1 (snd (SphereHopfCohomIso 2 f))

      two : (α ⌣ α) +ₕ (α ⌣ α) ≡ 0ₕ 8
      two = inject _ (pres· (snd pull) (α ⌣ α) (α ⌣ α) ∙ twice)

      vanishes : HopfInvariant 2 f ≡ pos 0
      vanishes = cong value
        (cong (λ q → subst (λ n → coHom n Target) q (α ⌣ α))
          (isSetℕ 8 8 _ refl) ∙ transportRefl _)
        ∙ cancel (value (α ⌣ α)) (sym (pres· (snd degree) (α ⌣ α) (α ⌣ α))
          ∙ cong value two ∙ pres1 (snd degree))

abstract
  zero : (x : π' 7 J.stage) → fst (GroupHom-HopfInvariant-π' 2) (fst (J.Q.A→B 6) x) ≡ pos 0
  zero = ST.elim (λ _ → isProp→isSet (isSetℤ _ _)) At.vanishes
