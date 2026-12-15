{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CriticalSuspension where

-- The critical kernel and the two marked lifts in π₁₇(S⁹).

module Square where
  -- The critical suspension π₁₇(S⁹) → π₁₈(S¹⁰) is onto. Its kernel has
  -- precisely two elements, distinguished constructively by the square.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (idEquiv; compEquiv)
  open import Cubical.Foundations.Isomorphism using (isoToEquiv)
  open import Cubical.Data.Empty using (⊥; isProp⊥)
  open import Cubical.Data.Nat using (ℕ; zero; suc; _∸_; znots)
  open import Cubical.Data.Nat.Order using (≤-refl)
  open import Cubical.Data.Fin.Base using (fone)
  open import Cubical.Data.Int.Base using (ℤ; pos; negsuc)
  open import Cubical.Data.List.Base using ([]; _∷_)
  open import Cubical.Data.Sum using (_⊎_; inl; inr; isProp⊎)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
  open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Homotopy.HSpace using (HSpace)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; ℤ·-negsuc)
  open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
  open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom)
  open import Hopf.Homotopy.SphericalHopfFromTranslations using (positiveSpherePaths)
  import Hopf.Homotopy.ConnectedHSpaceHopf as Connected
  import HopfInvariantOne.Geometry.Mod2SphereThom as Thom
  import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
  import HopfInvariantOne.Algebra.AdemWordCancellation as Adem
  import HopfInvariantOne.SteenrodSource.TotalSquares as Total
  import HopfInvariantOne.SteenrodSource.TotalAdem as Laws
  open import HopfInvariantOne.SteenrodSource.BasicLaws using (SqH-top)
  import HopfKernel.Brunerie as Brunerie
  import SquareOrder

  private
    -- On a class u of degree ten, Sq¹⁰ u = Sq² Sq⁸ u + Sq⁹ Sq¹ u.
    -- Two gaps in the Thom space therefore force u² to vanish.
    module Obstruction (X : Type₀) (c : Thom.Classes 10 X) where
      module M = Thom.Classes c
      module T = Total.Construction X
      module A = AbGroupStr (snd T.total)
      u : coHom 10 ℤ/2 X
      u = fst (fst M.lower) fone
      module C = Adem.At.With T.total (Laws.Construction.action X)
        (Exp.At.double-zero X) (T.ι 10 u)

      abstract
        impossible : isContr (coHom 11 ℤ/2 X) → isContr (coHom 18 ℤ/2 X) → ⊥
        impossible gap₁ gap₈ = T.Sq-reflects-nonzero 10 10 ≤-refl u
          (λ p → M.cup-square-nonzero (sym (SqH-top 10 ≤-refl u) ∙ p))
          (sym (A.+IdR _) ∙ cong (C.value (10 ∷ []) A.+_) (sym rest)
            ∙ C.cancels 5 ((10 ∷ []) ∷ (2 ∷ 8 ∷ []) ∷ (9 ∷ 1 ∷ []) ∷ []) refl)
          where
          two-eight : C.value (2 ∷ 8 ∷ []) ≡ A.0g
          two-eight = cong (fst (T.Sq 2))
            (T.Sq-lifts-zero 10 8 (2 , refl) u (isContr→isProp gap₈ _ _))
            ∙ IsGroupHom.pres1 (snd (T.Sq 2))
          nine-one : C.value (9 ∷ 1 ∷ []) ≡ A.0g
          nine-one = cong (fst (T.Sq 9))
            (T.Sq-lifts-zero 10 1 (9 , refl) u (isContr→isProp gap₁ _ _))
            ∙ IsGroupHom.pres1 (snd (T.Sq 9))
          rest : C.read ((2 ∷ 8 ∷ []) ∷ (9 ∷ 1 ∷ []) ∷ []) ≡ A.0g
          rest = cong₂ A._+_ two-eight (A.+IdR _ ∙ nine-one) ∙ A.+IdL _

    -- A multiplication would give an S⁹-family over S¹⁰ with total
    -- space S¹⁹. Its Thom class has nonzero square by Gysin exactness.
    abstract
      no-multiplication : ¬ HSpace (S₊∙ 9)
      no-multiplication h = Obstruction.impossible F.attachment F.classes
        (F.cohomology-gap 1 ≤-refl (8 , refl)) (F.cohomology-gap 8 (7 , refl) (1 , refl))
        where
        module H = Connected.Hopf h (positiveSpherePaths 8)
        module F = Thom.SphereFamily 8 18 (λ p → znots (cong (_∸ 9) p))
          (ptSn 10) H.family (idEquiv (S₊ 9))
          (compEquiv H.total-space-equiv (isoToEquiv (IsoSphereJoin 9 9)))

    module Involution (A : Group₀) (a : fst A)
      (twice : GroupStr._·_ (snd A) a a ≡ GroupStr.1g (snd A)) where
      open GroupStr (snd A)
      open GroupTheory A
      Either : fst A → Type₀
      Either x = (x ≡ 1g) ⊎ (x ≡ a)

      positive : (n : ℕ) → Either (pos n ℤ[ A ]· a)
      positive zero = inl refl
      positive (suc n) with positive n
      ... | inl p = inr (cong (a ·_) p ∙ ·IdR a)
      ... | inr p = inl (cong (a ·_) p ∙ twice)

      multiple : (z : ℤ) → Either (z ℤ[ A ]· a)
      multiple (pos n) = positive n
      multiple (negsuc n) with positive (suc n)
      ... | inl p = inl (ℤ·-negsuc A n a ∙ cong inv p ∙ inv1g)
      ... | inr p = inr (ℤ·-negsuc A n a ∙ cong inv p ∙ sym (invUniqueR twice))

  open Brunerie.Critical 7 public using (G; GΣ; E; w; square; IsMultiple;
    square-suspends-to-zero; kernel→multiple; multiple→kernel; suspension-onto)
  private module P = GroupStr (snd G)

  abstract
    nonzero : ¬ (square ≡ P.1g)
    nonzero p = PT.rec isProp⊥ no-multiplication (SquareOrder.FoldExtension.On.extend 7 p)

    twice : square P.· square ≡ P.1g
    twice = cong (square P.·_) (sym (P.·IdR square)) ∙ SquareOrder.OddSquare.On.twice 6 32 refl

    -- Nonvanishing makes the two alternatives disjoint. Thus we can
    -- remove the truncation in the critical suspension theorem.
    kernel : (x : fst G) → isInKer E x → (x ≡ P.1g) ⊎ (x ≡ square)
    kernel x p = PT.rec (isProp⊎ (P.is-set _ _) (P.is-set _ _)
        (λ a b → nonzero (sym b ∙ a)))
      (λ { (z , e) → subst I.Either e (I.multiple z) }) (kernel→multiple x p)
      where module I = Involution G square twice

module Lifts where
  -- Explicit lifts across the critical suspension. Neither a section of
  -- that surjection nor a choice of pointed nullhomotopies is required.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv using (retEq)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.HITs.Susp using (suspFun)
  open import Cubical.HITs.Pushout.Base using (inl; inr; push)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isMono)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting)
  open import HopfLiftDesuspension using (suspend-composite-at)
  open import BoundaryLift using (pinchMultiple; pinchMultiple-class)
  open import StableStems.ClassicalLow using (first)
  open import StableStems.Range using (module Stem)
  open import StableStems.Vanishing using (fourth-stem; fifth-stem)
  import StemSeven.Cyclic120 as Cyclic
  import StemSeven.LowExcision as Excision
  open import BS3OctonionicProjection using (projection)
  open import CayleyDicksonPointedProjection using (projection-pointed)
  open import HopfProducts using (module Suspensions)
  import StemSeven.EtaPre as Pre
  import MarkedProducts
  import Toda
  import NuBar
  import ConeEta
  open import SuspendedClasses using (S; up∙; normalize; compose; pointed)
  import ConeRepresentatives as R

  private
    G = π'Gr 16 (S₊∙ 9)
    E = suspMapπ'Hom {A = S₊∙ 9} 16

  σ₉ : S₊∙ 16 →∙ S₊∙ 9
  σ₉ = Suspensions.marked 7 projection 0

  η₁₆ : S₊∙ 17 →∙ S₊∙ 16
  η₁₆ = Suspensions.marked 1 HopfMap 13

  ση : fst G
  ση = ∣ σ₉ ∘∙ η₁₆ ∣₂

  abstract
    E-ση : fst E ση ≡ MarkedProducts.ση
    E-ση = cong ∣_∣₂ (suspend-composite-at 15 16 σ₉ η₁₆)

    twice-ση : pos 2 ℤ[ G ]· ση ≡ 1π' 17
    twice-ση = sym (homPresℤ· post ∣ η₁₆ ∣₂ (pos 2))
      ∙ cong (fst post) (Cyclic.Chart.period 1 (Stem.G 1 13) (first 13) ∣ η₁₆ ∣₂)
      ∙ IsGroupHom.pres1 (snd post)
      where
      post : GroupHom (Stem.G 1 13) G
      post = π'∘∙Hom 16 σ₉

  ν₉ : S₊∙ 12 →∙ S₊∙ 9
  ν₉ = Suspensions.marked 3 projection-pointed 4

  η₁₂ : S₊∙ 13 →∙ S₊∙ 12
  η₁₂ = Suspensions.marked 1 HopfMap 9

  ν₁₃ : S₊∙ 16 →∙ S₊∙ 13
  ν₁₃ = Suspensions.marked 3 projection-pointed 8

  module Bracket (f : S₊∙ 12 →∙ S₊∙ 9) (a : S₊∙ 13 →∙ S₊∙ 12) (β : S₊∙ 15 →∙ S₊∙ 12)
    (fg : isContr (fst (Stem.G 4 3))) (gh : isContr (fst (Stem.G 4 6)))
    (l : isContr (fst (Stem.G 5 2))) (r : isContr (fst (Stem.G 5 5)))
    (kill : pos 2 ℤ[ Stem.G 1 9 ]· ∣ a ∣₂ ≡ 1π' 13) where
    b = suspMap 14 β
    module T = Toda.Triple f a b
    private
      abstract
        left : ∣ f ∘∙ a ∣₂ ≡ 1π' 13
        left = isContr→isProp fg _ _
        right : ∣ a ∘∙ b ∣₂ ≡ 1π' 16
        right = isContr→isProp gh _ _
    module B = T.Unique.Defined l r left right
    open B public using (member; computes; unique; bracket)

    -- The degree-two maps commute with the right factor. Precomposition
    -- is additive because this factor is itself a suspension.
    private module Scalar = Toda.Order.Scalar 15 12 f a b l r
    abstract
      commute : ∣ b ∘∙ pinchMultiple 2 (idfun∙ (S₊∙ 16)) ∣₂
        ≡ ∣ pinchMultiple 2 (idfun∙ (S₊∙ 13)) ∘∙ b ∣₂
      commute = cong (fst post) (sym (pinchMultiple-class 15 2 (idfun∙ _)))
        ∙ homPresℤ· post ∣ idfun∙ _ ∣₂ (pos 2)
        ∙ cong (pos 2 ℤ[ Stem.G 3 8 ]·_) (cong ∣_∣₂ (∘∙-idˡ b ∙ sym (∘∙-idʳ b)))
        ∙ sym (homPresℤ· pre ∣ idfun∙ _ ∣₂ (pos 2))
        ∙ cong (fst pre) (pinchMultiple-class 12 2 (idfun∙ _))
        where
        post : GroupHom (π'Gr 15 (S₊∙ 16)) (Stem.G 3 8)
        post = π'∘∙Hom 15 b
        pre : GroupHom (π'Gr 12 (S₊∙ 13)) (Stem.G 3 8)
        pre = Pre.With.At.by β (S₊∙ 13)

      twice : pos 2 ℤ[ G ]· bracket ≡ 1π' 17
      twice = PT.rec (ST.squash₂ _ _) (λ { (p , q) →
        cong (pos 2 ℤ[ G ]·_) (computes p q)
        ∙ Scalar.At.annihilate 2 commute kill p q }) B.choices

  open Bracket ν₉ η₁₂ (Suspensions.marked 3 projection-pointed 7)
    (fourth-stem 3) (fourth-stem 6) (fifth-stem 2) (fifth-stem 5)
    (Cyclic.Chart.period 1 (Stem.G 1 9) (first 9) ∣ η₁₂ ∣₂)
    public using (module T; module B; member; computes; unique)
    renaming (bracket to ν̄; twice to twice-ν̄)

  private
    module N = Suspensions 3 projection-pointed
    module U = NuBar.T
    module X = Excision.On 12 11 (S₊∙ 12) (fst η₁₂) (sphereConnected 12)
    module K = X.At 16 1 (7 , refl) (λ x → isContr→isProp (fifth-stem 5) _ _)
    module P = GroupStr (snd K.G)
    module Ext = ConeEta.TodaCone
    j = PointedArrow.quotient NuBar.η₁₃
    e₆ : S 6 R.B →∙ T.C
    e₆ = ≃∙map (R.C.equiv 6)
    back : U.C →∙ S 7 R.B
    back = ≃∙map (invEquiv∙ (R.C.equiv 7))

    abstract
      -- The collapse of Cη₁₂ is injective on π₁₇ by excision and π₅ˢ = 0.
      mono : isMono (π'∘∙Hom 16 T.projection)
      mono = isInjective→isMono K.send (λ x p → sym (P.·IdR x) ∙ K.kernel x p)

      collapse : (x : typ T.C) → fst T.projection x ≡ connecting (fst η₁₂) x
      collapse (inl tt) = refl
      collapse (inr _) = refl
      collapse (push _ t) = refl

      six : up∙ 6 R.ν₈ ≡ NuBar.ν₁₄
      six = cong (up∙ 6) (sym (N.agrees 3)) ∙ N.agrees 9

    -- A common lift in Cη₆ gives the coextension at six suspensions
    -- and computes the stable bracket at seven suspensions.
    module At (v : S₊∙ 11 →∙ R.B) (lifted : R.q ∘∙ v ≡ R.ν₈) where
      v₆ = up∙ 6 v
      v₇ = up∙ 7 v

      abstract
        projected : ∣ T.projection ∘∙ (e₆ ∘∙ v₆) ∣₂ ≡ ∣ NuBar.ν₁₄ ∣₂
        projected = pointed (isConnectedSubtr 3 12 (sphereConnected 14))
          (T.projection ∘∙ (e₆ ∘∙ v₆)) NuBar.ν₁₄
          (funExt (λ x → collapse (fst e₆ (fst v₆ x)) ∙ R.C.top 6 (fst v₆ x))
            ∙ cong fst (sym (compose 6 R.q v) ∙ cong (up∙ 6) lifted ∙ six))

        coextension : (q : T.Right) → ∣ T.coextension q ∣₂ ≡ ∣ e₆ ∘∙ v₆ ∣₂
        coextension q = mono {∣ T.coextension q ∣₂} {∣ e₆ ∘∙ v₆ ∣₂}
          (cong ∣_∣₂ (T.lift q) ∙ sym projected)

      module Extend (p : T.Left) where
        f = T.extension p ∘∙ e₆
        g = up∙ 1 f
        F = g ∘∙ back

        abstract
          -- The restriction of the suspended extension is ν₁₀.
          bottom : ∣ F ∘∙ j ∣₂ ≡ ∣ NuBar.ν₁₀ ∣₂
          bottom = pointed (isConnectedSubtr 3 8 (sphereConnected 10)) (F ∘∙ j) NuBar.ν₁₀
            (funExt (λ a → cong (fst g) (cong (fst back) (sym (R.C.bottom 7 a))
              ∙ retEq (fst (R.C.equiv 7)) (fst (up∙ 7 R.i) a)))
            ∙ cong fst (sym (compose 1 f (up∙ 6 R.i)))
            ∙ cong suspFun (funExt (λ a → cong (fst (T.extension p)) (R.C.bottom 6 a)
              ∙ T.restrict p a))
            ∙ cong fst (normalize 11 ν₉))

          -- π₅ˢ = 0 also makes this extension unique.
          extension : (r : U.Left) → ∣ F ∣₂ ≡ ∣ U.extension r ∣₂
          extension r = Ext.unique ∣ F ∣₂ bottom ∙ sym (Ext.unique ∣ U.extension r ∣₂
            (pointed (isConnectedSubtr 3 8 (sphereConnected 10))
              (U.extension r ∘∙ j) NuBar.ν₁₀ (funExt (U.restrict r))))

          unstable : (q : T.Right) → ν̄ ≡ ∣ f ∘∙ v₆ ∣₂
          unstable q = computes p q
            ∙ cong (fst (π'∘∙Hom 16 (T.extension p))) (coextension q)
            ∙ cong ∣_∣₂ (sym (∘∙-assoc (T.extension p) e₆ v₆))

          stable : (r : U.Left) → ∣ g ∘∙ v₇ ∣₂ ≡ NuBar.ν̄
          stable r = pointed (isConnectedSubtr 3 8 (sphereConnected 10))
              (g ∘∙ v₇) (F ∘∙ (R.e₇ ∘∙ v₇)) (funExt λ x →
                cong (fst g) (sym (retEq (fst (R.C.equiv 7)) (fst v₇ x))))
            ∙ cong (ST.map (_∘∙ (R.e₇ ∘∙ v₇))) (extension r)
            ∙ R.At.bracket v lifted r

          compare : (q : T.Right) (r : U.Left) → fst E ν̄ ≡ NuBar.ν̄
          compare q r = cong (fst E) (unstable q)
            ∙ cong ∣_∣₂ (sym (normalize 16 (f ∘∙ v₆)) ∙ compose 1 f v₆)
            ∙ stable r

  abstract
    E-ν̄ : fst E ν̄ ≡ NuBar.ν̄
    E-ν̄ = PT.rec3 (ST.squash₂ _ _) (λ z x y →
      At.Extend.compare (fst z) (snd z) (fst x) (snd x) (fst y))
      R.lifts B.choices NuBar.B.choices
