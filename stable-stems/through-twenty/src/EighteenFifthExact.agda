{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenFifthExact where

private module SixFifthColumn where
  private module OddWordFifth where
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.GroupoidLaws using (cong₂Funct; rUnit)
    open import Cubical.Data.Nat using (isSetℕ; module PlusBis)
    open import Cubical.Data.Sigma using (_×_)
    open import Cubical.HITs.Sn using (S₊; S₊∙)
    open import Cubical.HITs.Susp using (north; south; merid)
    open import Cubical.HITs.Truncation using (∣_∣ₕ)
    import Cubical.HITs.SetTruncation as ST
    import Cubical.HITs.James.Base as J
    open import Cubical.ZCohomology.Base
    open import Cubical.ZCohomology.GroupStructure
    open import Cubical.ZCohomology.RingStructure.CupProduct
    open import Cubical.ZCohomology.RingStructure.RingLaws
    open import Cubical.ZCohomology.RingStructure.GradedCommutativity
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import SixColumnsWords
    open import OddWordFourth using (next; quartic)
    open import SixColumnsProduct using (mixed)
    import StemSeven.JamesInduction as Ind
    open PlusBis
    private
      S = S₊ 5
      u : S → coHomK 5
      u = ∣_∣ₕ
      sq : (x : S) → (u x ⌣ₖ u x) ≡ 0ₖ 10
      sq north = refl
      sq south = refl
      sq (merid a i) k = (cong₂Funct (_⌣ₖ_ {n = 5} {m = 5})
        (cong u (merid a)) (cong u (merid a))
        ∙ sym (rUnit (λ j → u (merid a j) ⌣ₖ u north))
        ∙ (λ t j → ⌣ₖ-0ₖ 5 5 (u (merid a j)) t)) k i

      skew : {A : Type₀} (x y : coHom 5 A) → x ⌣ y ≡ -ₕ (y ⌣ x)
      skew {A} x y = gradedComm-⌣ 5 5 x y ∙ -ₕ^-OddOdd 5 5 refl refl _
        ∙ cong -ₕ_ (cong (λ p → subst (λ n → coHom n A) p (y ⌣ x)) (isSetℕ _ _ (+'-comm 5 5) refl)
        ∙ transportRefl _)

      module B = Ind.On (S₊∙ 5) 10 (λ w → linear w ⌣ₖ linear w) (λ _ → 0ₖ 10)
      step : {A : Type₀} (x : A → S) (v : A → Words) → B.Law v → B.Law (λ t → x t J.∷ v t)
      step {A} x v h = rightDistr-⌣ 5 5 a b (a +ₕ b)
        ∙ cong₂ _+ₕ_ (leftDistr-⌣ 5 5 a a b ∙ cong (_+ₕ (a ⌣ b)) (cong ST.∣_∣₂
            (funExt λ t → sq (x t))) ∙ lUnitₕ _ (a ⌣ b))
          (leftDistr-⌣ 5 5 b a b ∙ cong ((b ⌣ a) +ₕ_) h ∙ rUnitₕ _ _ ∙ skew b a)
        ∙ rCancelₕ _ (a ⌣ b)
        where
        a = ST.∣ (λ t → u (x t)) ∣₂
        b = ST.∣ (λ t → linear (v t)) ∣₂

      square : ST.∣ (λ w → linear w ⌣ₖ linear w) ∣₂ ≡ 0ₕ 10
      square = B.induction (0ₖ-⌣ₖ 5 5 (0ₖ 5)) step

      module _ {A : Type₀} where
        assoc : (x y : coHom 5 A) (z : coHom 15 A) → x ⌣ (y ⌣ z) ≡ (x ⌣ y) ⌣ z
        assoc x y z = assoc-⌣ 5 5 15 x y z
          ∙ cong (λ p → subst (λ k → coHom k A) p ((x ⌣ y) ⌣ z))
            (isSetℕ _ _ (sym (+'-assoc 5 5 15)) refl) ∙ transportRefl _
        swap : (x y : coHom 5 A) (z : coHom 15 A) → x ⌣ (y ⌣ z) ≡ -ₕ (y ⌣ (x ⌣ z))
        swap x y z = assoc x y z ∙ cong (_⌣ z) (skew x y)
          ∙ sym (-ₕDistₗ 10 15 (y ⌣ x) z) ∙ cong -ₕ_ (sym (assoc y x z))

      vanish : ST.∣ (λ w → linear w ⌣ₖ cubic w) ∣₂ ≡ 0ₕ 20
      vanish = cong (ST.∣ linear ∣₂ ⌣_) (sym mixed)
        ∙ assoc-⌣ 5 5 10 x x y
        ∙ cong (λ p → subst (λ k → coHom k Words) p ((x ⌣ x) ⌣ y))
          (isSetℕ _ _ (sym (+'-assoc 5 5 10)) refl) ∙ transportRefl _
        ∙ cong (_⌣ y) square ∙ 0ₕ-⌣ 10 10 y
        where
        x = ST.∣ linear ∣₂
        y = ST.∣ quadratic ∣₂

    quintic : Words → coHomK 25
    quintic = next 20 quartic

    private
      module D = Ind.On (S₊∙ 5) 25 (λ w → linear w ⌣ₖ quartic w) quintic
      cons : {A : Type₀} (x : A → S) (v : A → Words) → D.Law v → D.Law (λ t → x t J.∷ v t)
      cons {A} x v h = rightDistr-⌣ 5 20 a b ((a ⌣ c) +ₕ d)
        ∙ cong₂ _+ₕ_ (leftDistr-⌣ 5 20 a (a ⌣ c) d
            ∙ cong (_+ₕ (a ⌣ d)) (assoc a a c ∙ cong (_⌣ c) (cong ST.∣_∣₂
              (funExt λ t → sq (x t))) ∙ 0ₕ-⌣ 10 15 c) ∙ lUnitₕ _ (a ⌣ d))
          (leftDistr-⌣ 5 20 b (a ⌣ c) d
            ∙ cong₂ _+ₕ_ (swap b a c ∙ cong -ₕ_ (cong (a ⌣_) (cong (coHomFun 20 v) vanish)
              ∙ ⌣-0ₕ 5 20 a) ∙ GroupTheory.inv1g (coHomGr 25 A)) h ∙ lUnitₕ _ ST.∣ (λ t → quintic (v t)) ∣₂)
        where
        a = ST.∣ (λ t → u (x t)) ∣₂
        b = ST.∣ (λ t → linear (v t)) ∣₂
        c = ST.∣ (λ t → cubic (v t)) ∣₂
        d = ST.∣ (λ t → quartic (v t)) ∣₂

    abstract
      fifth : ST.∣ (λ w → linear w ⌣ₖ quartic w) ∣₂ ≡ ST.∣ quintic ∣₂
      fifth = D.induction (0ₖ-⌣ₖ 5 20 (0ₖ 20)) cons

  private module SixMixedExtension where
    -- Extend any product with the five-dimensional class along ΩS⁶
    -- by currying the positive-degree factor.
    open import Cubical.Foundations.Prelude
    open import Cubical.Foundations.Pointed
    open import Cubical.Foundations.Pointed.Homogeneous
    open import Cubical.Foundations.HLevels
    open import Cubical.Foundations.GroupoidLaws using (lUnit)
    open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
    open import Cubical.Data.Nat using (ℕ; suc; _+_)
    open import Cubical.Algebra.AbGroup.Base using (AbGroup)
    open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
    open import Cubical.HITs.Susp using (north; south; merid; toSusp)
    import Cubical.HITs.Truncation as T
    open import Cubical.Homotopy.Connected using (module elim; isConnectedFunSubtr)
    open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
    open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM; 0ₖ)
    open import Cubical.Homotopy.EilenbergMacLane.Properties
      using (Iso-EM-ΩEM+1; isHomogeneousEM; isOfHLevel→∙EM)
    open import Cubical.ZCohomology.Base using (coHomK; coHomK-ptd)
    open import Cubical.ZCohomology.Properties using (isConnectedKn)
    open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_)
    open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
    import SixColumnsWords as W
    open import SixRestriction using (U; V; encode; one; module Extend)

    import SixColumnsExtension as C

    module At (A : AbGroup ℓ-zero) (k : ℕ) where
      module Constant = C.On.Constant A
      private
        σ = toSusp (S₊∙ 5)
        linear : U → coHomK 5
        linear w = W.linear (fst encode w)
        at-unit : (x : S₊ 5) → linear (σ x) ≡ T.∣ x ∣ₕ
        at-unit x = cong W.linear (one x) ∙ W.one x
        module E = Extend A (6 + k)
        Z = coHomK-ptd (1 + k)
        Y = EM∙ A (6 + k)

        below : isProp (Z →∙ EM∙ A k)
        below u v = →∙Homogeneous≡ (isHomogeneousEM {G = A} k) (funExt λ x →
            cong (T.rec (hLevelEM A k) (fst u)) (isContr→isProp (isConnectedKn k) T.∣ x ∣ₕ T.∣ pt Z ∣ₕ)
          ∙ snd u ∙ sym (snd v)
          ∙ cong (T.rec (hLevelEM A k) (fst v)) (isContr→isProp (isConnectedKn k) T.∣ pt Z ∣ₕ T.∣ x ∣ₕ))

        level : isOfHLevel 7 (Z →∙ Y)
        level = isOfHLevel→∙EM (5 + k) 5 (isOfHLevel→∙EM (4 + k) 4 (isOfHLevel→∙EM (3 + k) 3
          (isOfHLevel→∙EM (2 + k) 2 (isOfHLevel→∙EM (1 + k) 1 (isOfHLevel→∙EM k 0 below)))))

      module Product (multiply : coHomK 5 → Z →∙ Y) where
        private
          l r : U → Z →∙ Y
          fst (l w) z = E.extend (λ x → fst (multiply T.∣ x ∣ₕ) z) w
          snd (l w) = cong (λ g → E.extend g w) (funExt λ x → snd (multiply T.∣ x ∣ₕ))
            ∙ Constant.constant (6 + k) (pt Y) w
          r w = multiply (linear w)

          abstract
            agree : l ≡ r
            agree = isoFunInjective (elim.isIsoPrecompose σ 7 (λ _ → (Z →∙ Y) , level)
              (isConnectedFunSubtr 7 3 σ (isConnectedσ 4 (sphereConnected 5)))) l r
              (funExt λ x → →∙Homogeneous≡ (isHomogeneousEM {G = A} (6 + k))
                (funExt λ z → E.letter (λ y → fst (multiply T.∣ y ∣ₕ) z) x)
                ∙ cong multiply (sym (at-unit x)))

        mixed : (h : U → V) (c : V → coHomK (1 + k)) →
          E.compare h (λ v x → fst (multiply T.∣ x ∣ₕ) (c v))
            ≡ (λ w → fst (multiply (linear w)) (c (h w)))
        mixed h c = funExt λ w → cong (λ g → fst (g w) (c (h w))) agree

  open import Cubical.Foundations.Prelude hiding (lower)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Equiv
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
  open import Cubical.ZCohomology.Base using (coHomK-ptd; coHomK)
  open import WordClasses using (module Step)
  open import DividedCoordinates using (cup)
  open import CohomologyCoordinates
  open import OddWordFourth using (quartic)
  open import SixColumnsWords using (linear; quadratic)
  open import SixFourthCoefficient using (fourth; second)
  import SixFourthCoefficient as C
  open import SixRestriction using (U; V; encode; u; module Extend)
  import SixRestriction as R
  import CoefficientShift as Shift
  import FiveColumns

  open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_; _⌣ₖ_)
  open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
  open OddWordFifth using (quintic; fifth)
  module M₅ = SixMixedExtension
  import SixFourthColumn as Four

  module On (h : Ω (S₊∙ 6) →∙ Ω (S₊∙ 11))
    (p : S.∣ u ∘ fst h ∣₂ ≡ S.∣ quadratic ∘ fst encode ∣₂)
    (A : AbGroup ℓ-zero) where
    private
      module Q = FiveColumns.Summands V (S₊∙ 5) A 25
      module D = Four.Classes A
      X = coHomK-ptd 25 →∙ EM∙ A 25
      col = S.map (Extend.compare A 25 (fst h))

      source : X ≃ S.∥ (V → typ (S₊∙ 5) → EM A 25) ∥₂
      source = compEquiv (Shift.On.shift 5 18 A g , Shift.On.shifts 5 18 A g)
        (compEquiv (realize 20 second (S₊∙ 5 →∙ EM∙ A 25 ∙) ,
          subst (Coordinates 20 second) (sym (With.sphere A 5 20)) D.upper)
          (S.map Q.forget , Q.mixed (R.On.away A 2 4 4 refl)))
        where
        g = cup 5 20

      multiply : X → coHomK 5 → coHomK-ptd 20 →∙ EM∙ A 25
      fst (multiply f x) z = fst f (x ⌣ₖ z)
      snd (multiply f x) = cong (fst f) (⌣ₖ-0ₖ 5 20 x) ∙ snd f

      abstract
        four : Coordinates 20 quartic (EM∙ A 20)
        four = subst (λ q → Coordinates 20 q (EM∙ A 20))
          (funExt λ w → cong quartic (secEq encode w))
          (transport-coordinates (invEquiv encode) 20 fourth (EM∙ A 20) D.lower)

        five : Coordinates 25 (quintic ∘ fst encode) (EM∙ A 25)
        five = transport-coordinates encode 25 quintic (EM∙ A 25)
          (Step.raise A 4 18 quartic quintic (Shift.On.shift 5 18 A (cup 5 20))
            (Shift.On.shifts 5 18 A (cup 5 20)) (λ f w x → With.At.add A 24 f _ _) four)

        product : S.∣ (λ w → linear (fst encode w) ⌣ₖ second (fst h w)) ∣₂
          ≡ S.∣ quintic ∘ fst encode ∣₂
        product = cong (S.∣ linear ∘ fst encode ∣₂ ⌣_) (C.On.formula h p)
          ∙ cong (S.map (_∘ fst encode)) fifth

        formula : (f : X) → col (fst source f) ≡ realize 25 (quintic ∘ fst encode) (EM∙ A 25) f
        formula f = cong S.∣_∣₂ (M₅.At.Product.mixed A 19 (multiply f) (fst h) second)
          ∙ cong (S.map (fst f ∘_)) product

    abstract
      twenty-five : isEquiv col
      twenty-five = rCancelIsEquiv col (fst source)
        (subst isEquiv (sym (funExt formula)) five) (snd source)

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (pt)
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import FibreCohomology using (fibre; down)
open import SixFibreDetection using (All; detect)
open import SixHopfParity using (module L)
import SixRestriction as R
import SixJames
import SixFibre

import SixFourthFibre as Old
open import Cubical.Data.Nat.Base using (ℕ; suc)
import SixClassification

Z = π'Gr 24 (S₊∙ 11)
module On (h : SixJames.James) (p : SixJames.Agreement h) where
  open Old.On h p public using (module D; module F; module G; module Range; lift)

  -- The fifth column is the last nonzero column below degree 30.
  -- This entire range uses the same comparison of James fibres.
  abstract
    through : All G.fib 27
    through U = fibre (fst D.j) (isConnectedSubtr 3 3 D.first) U 27
      (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl)
        U 28 (Range.C.embedding U 29 (((((((((Range.through U ,
          Range.off U 16 (Range.N.away U 2 0 8 refl) (Range.N.away U 1 5 3 refl)
            (Range.Dom.away U 4 0 3 refl)) ,
          Range.off U 17 (Range.N.away U 2 1 7 refl) (Range.N.away U 1 6 2 refl)
            (Range.Dom.away U 4 1 2 refl)) ,
          Range.off U 18 (Range.N.away U 2 2 6 refl) (Range.N.away U 1 7 1 refl)
            (Range.Dom.away U 4 2 1 refl)) ,
          Range.off U 19 (Range.N.away U 2 3 5 refl) (Range.N.away U 1 8 0 refl)
            (Range.Dom.away U 4 3 0 refl)) , SixFifthColumn.On.twenty-five h (SixClassification.On.pulls h p) U) ,
          Range.off U 21 (Range.N.away U 2 5 3 refl) (Range.N.away U 2 0 8 refl)
            (Range.Dom.away U 5 0 3 refl)) ,
          Range.off U 22 (Range.N.away U 2 6 2 refl) (Range.N.away U 2 1 7 refl)
            (Range.Dom.away U 5 1 2 refl)) ,
          Range.off U 23 (Range.N.away U 2 7 1 refl) (Range.N.away U 2 2 6 refl)
            (Range.Dom.away U 5 2 1 refl)) ,
          Range.off U 24 (Range.N.away U 2 8 0 refl) (Range.N.away U 2 3 5 refl)
            (Range.Dom.away U 5 3 0 refl))))) (pt F.fib)

    lowers : (n : ℕ) → All G.fib (suc n) → All G.fib n
    lowers n a U = down U n (a U)

    comparison : (n : ℕ) → All G.fib (suc (suc n)) → isEquiv (fst (G.A→B (suc n)))
    comparison n a = SixFibre.Along.inclusion D.j n
      (detect n G.fib (isConnectedSubtr 3 6 D.second) (lowers (suc n) a))
      (detect (suc n) G.fib (isConnectedSubtr 3 6 D.second) a)

  through₂₆ = lowers 26 through
  through₂₅ = lowers 25 through₂₆
  through₂₄ = lowers 24 through₂₅
  acyclic = lowers 23 through₂₄
  upper = comparison 21 acyclic
  module Next = L.Degree h D.j (λ _ → refl) 22 upper
  open Next public using (exact; boundary; hit; following; previous)
  open L.With h D.j (λ _ → refl) 22 public using (annihilate)
