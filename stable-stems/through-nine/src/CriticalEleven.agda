{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CriticalEleven where

-- The critical suspensions for S¹¹ and S¹⁰.

module Square where
  -- The critical suspension π₂₁(S¹¹) → π₂₂(S¹²) is onto. Its kernel has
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
    -- Sq⁴ Sq⁸ = Sq¹² + Sq¹¹ Sq¹ + Sq¹⁰ Sq². A class of degree
    -- twelve with Sq¹, Sq² and Sq⁸ zero therefore has zero square.
    module Obstruction (X : Type₀) (c : Thom.Classes 12 X) where
      module M = Thom.Classes c
      module T = Total.Construction X
      module A = AbGroupStr (snd T.total)
      u : coHom 12 ℤ/2 X
      u = fst (fst M.lower) fone
      module C = Adem.At.With T.total (Laws.Construction.action X)
        (Exp.At.double-zero X) (T.ι 12 u)

      abstract
        impossible : isContr (coHom 13 ℤ/2 X) → isContr (coHom 14 ℤ/2 X)
          → isContr (coHom 20 ℤ/2 X) → ⊥
        impossible gap₁ gap₂ gap₈ = T.Sq-reflects-nonzero 12 12 ≤-refl u
          (λ p → M.cup-square-nonzero (sym (SqH-top 12 ≤-refl u) ∙ p))
          (sym (A.+IdR _) ∙ cong (C.value (12 ∷ []) A.+_) (sym rest)
            ∙ C.cancels 2 ((12 ∷ []) ∷ (4 ∷ 8 ∷ []) ∷ (11 ∷ 1 ∷ []) ∷ (10 ∷ 2 ∷ []) ∷ []) refl)
          where
          four-eight : C.value (4 ∷ 8 ∷ []) ≡ A.0g
          four-eight = cong (fst (T.Sq 4))
            (T.Sq-lifts-zero 12 8 (4 , refl) u (isContr→isProp gap₈ _ _))
            ∙ IsGroupHom.pres1 (snd (T.Sq 4))
          eleven-one : C.value (11 ∷ 1 ∷ []) ≡ A.0g
          eleven-one = cong (fst (T.Sq 11))
            (T.Sq-lifts-zero 12 1 (11 , refl) u (isContr→isProp gap₁ _ _))
            ∙ IsGroupHom.pres1 (snd (T.Sq 11))
          ten-two : C.value (10 ∷ 2 ∷ []) ≡ A.0g
          ten-two = cong (fst (T.Sq 10))
            (T.Sq-lifts-zero 12 2 (10 , refl) u (isContr→isProp gap₂ _ _))
            ∙ IsGroupHom.pres1 (snd (T.Sq 10))
          rest : C.read ((4 ∷ 8 ∷ []) ∷ (11 ∷ 1 ∷ []) ∷ (10 ∷ 2 ∷ []) ∷ []) ≡ A.0g
          rest = cong₂ A._+_ four-eight
            (cong₂ A._+_ eleven-one (A.+IdR _ ∙ ten-two) ∙ A.+IdL _) ∙ A.+IdL _

    -- A multiplication would give a sphere family over S¹² with
    -- total space S²³ and a Thom class of nonzero square.
    abstract
      no-multiplication : ¬ HSpace (S₊∙ 11)
      no-multiplication h = Obstruction.impossible F.attachment F.classes
        (F.cohomology-gap 1 ≤-refl (10 , refl)) (F.cohomology-gap 2 (1 , refl) (9 , refl))
        (F.cohomology-gap 8 (7 , refl) (3 , refl))
        where
        module H = Connected.Hopf h (positiveSpherePaths 10)
        module F = Thom.SphereFamily 10 22 (λ p → znots (cong (_∸ 11) p))
          (ptSn 12) H.family (idEquiv (S₊ 11))
          (compEquiv H.total-space-equiv (isoToEquiv (IsoSphereJoin 11 11)))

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

  open Brunerie.Critical 9 public using (G; GΣ; E; w; square; IsMultiple;
    square-suspends-to-zero; kernel→multiple; multiple→kernel; suspension-onto)
  private module P = GroupStr (snd G)

  abstract
    nonzero : ¬ (square ≡ P.1g)
    nonzero p = PT.rec isProp⊥ no-multiplication (SquareOrder.FoldExtension.On.extend 9 p)

    twice : square P.· square ≡ P.1g
    twice = cong (square P.·_) (sym (P.·IdR square)) ∙ SquareOrder.OddSquare.On.twice 8 50 refl

    -- Nonvanishing makes the two alternatives disjoint. Thus we can
    -- remove the truncation in the critical suspension theorem.
    kernel : (x : fst G) → isInKer E x → (x ≡ P.1g) ⊎ (x ≡ square)
    kernel x p = PT.rec (isProp⊎ (P.is-set _ _) (P.is-set _ _)
        (λ a b → nonzero (sym b ∙ a)))
      (λ { (z , e) → subst I.Either e (I.multiple z) }) (kernel→multiple x p)
      where module I = Involution G square twice

module Ten where
  -- In π₁₉(S¹⁰) the kernel is infinite cyclic.
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Int.Base using (ℤ; pos)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  import HopfKernel.Brunerie as Brunerie
  import SquareOrder

  open Brunerie.Critical 8 public using (G; GΣ; E; w; square; IsMultiple;
    square-suspends-to-zero; kernel→multiple; multiple→kernel; suspension-onto)

  infinite : (z : ℤ) → z ℤ[ G ]· square ≡ GroupStr.1g (snd G) → z ≡ pos 0
  infinite = SquareOrder.EvenSquare.On.infinite 8 tt
