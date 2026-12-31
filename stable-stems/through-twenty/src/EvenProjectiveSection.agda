{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EvenProjectiveSection where

-- Every positive even class on CP∞ or on CP∞ × CP∞ comes with a
-- pointed representative and actual nullhomotopies of all its odd
-- squares. This uses induction on the unique Gysin quotients.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_)
open import ProbeTwoReduction using (X; module M; module N)
import ProbePairGysin as Pair
import IntegralCupSection

private module ProjectivePairInduction where
  -- Induction with data on positive even cohomology. The Gysin
  -- quotient and the axis remainder are determined, so the target
  -- of the induction need not be a proposition.
  open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
  import Cubical.HITs.SetTruncation as ST
  open import TowerProbeBase using (B)
  open import ProbePairIntegral using (even; module Step)
  import ComplexProjectiveGysin as Single

  module On (F : (U : Pointed₀) (n : ℕ) → IntegralCupSection.On.H U (2 + n) → Type)
      (one : (x : M.H 2) → F X 0 x) (two : (x : N.H 2) → F B 0 x)
      (sum : (n : ℕ) {x y : N.H (2 + n)} → F B n x → F B n y → F B n (x +ₕ y))
      (along : (n : ℕ) (x : M.H (2 + n)) → F X n x → F B n (Pair.pull (2 + n) x))
      (times : (U : Pointed₀) (n : ℕ) {u : IntegralCupSection.On.H U 2}
        {x : IntegralCupSection.On.H U (2 + n)} → F U 0 u → F U n x →
        F U (2 + n) (IntegralCupSection.On.cupH⁺ U 2 (2 + n) u x)) where
    private
      module Next (n : ℕ) where
        module A = Single.In (2 + n) using (on-map; step)
        module D = Pair.In (2 + n) using (on-map; step)

        abstract
          first : (x : M.H (2 + n)) → F X n x → F X (2 + n) (fst A.step x)
          first x f = subst (F X (2 + n)) (sym (mul x)) (times X n (one Single.euler) f)
            where
            mul : (t : M.H (2 + n)) → fst A.step t ≡ M.cupH⁺ 2 (2 + n) Single.euler t
            mul = ST.elim (λ _ → ST.isSetPathImplicit) A.on-map

          second : (x : N.H (2 + n)) → F B n x → F B (2 + n) (fst D.step x)
          second x f = subst (F B (2 + n)) (sym (mul x)) (times B n (two Pair.euler) f)
            where
            mul : (t : N.H (2 + n)) → fst D.step t ≡ N.cupH⁺ 2 (2 + n) Pair.euler t
            mul = ST.elim (λ _ → ST.isSetPathImplicit) D.on-map

    abstract
      single : (k : ℕ) (x : M.H (2 + even k)) → F X (even k) x
      single zero = one
      single (suc k) x = subst (F X (2 + even k)) (snd r)
        (Next.first (even k) (fst r) (single k (fst r)))
        where
        r : Σ[ t ∈ M.H (2 + even k) ] fst (Single.In.step (2 + even k)) t ≡ x
        r = Step.quotient (even k) x

      pair : (k : ℕ) (x : N.H (2 + even k)) → F B (even k) x
      pair zero = two
      pair (suc k) x = subst (F B (2 + even k)) (sym (snd r))
        (sum (2 + even k)
          (Next.second (even k) (fst r) (pair k (fst r)))
          (along (2 + even k) y (single (suc k) y)))
        where
        y : M.H (4 + even k)
        y = Pair.fst-coord (4 + even k) x
        r : Σ[ t ∈ N.H (2 + even k) ]
          x ≡ fst (Pair.In.step (2 + even k)) t +ₕ Pair.pull (4 + even k) y
        r = Pair.In.split (2 + even k) x

open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (rUnitₖ)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺-additive)
open import HopfInvariantOne.SteenrodSource.CupArithmetic using (mul; mul-zero-left)
open import TowerProbeBase using (B; module I)
open import PointwiseEven using (Even; integral; product)
open import PointwiseAdem using (add)
open import SuspendedProjectiveClass using (K)
import ProbeTwoReduction as Small

module At (U : Pointed₀) where
  module A = IntegralCupSection.On U
  Represents : (n : ℕ) → A.H (2 + n) → Type
  Represents n x = Σ[ f ∈ (U →∙ K (2 + n)) ]
    (∣ fst f ∣₂ ≡ x) × ((z : typ U) → Even (2 + n) (fst f z))

  abstract
    base : (x : A.H 2) → A.Represents 0 x → Represents 0 x
    base x (f , p) = (I.s ∘∙ f) , p , (λ z → integral (fst f z))

    sum : (n : ℕ) {x y : A.H (2 + n)} → Represents n x → Represents n y → Represents n (x +ₕ y)
    sum n (f , p , a) (g , q , b) = ((λ z → add (2 + n) (fst f z) (fst g z)) ,
      (cong₂ (add (2 + n)) (snd f) (snd g) ∙ rUnitₖ (2 + n) _)) , cong₂ _+ₕ_ p q ,
      (λ z i h → Sq⁺-additive (2 + n) i (fst f z) (fst g z)
        ∙ cong₂ (add ((2 + n) + i)) (a z i h) (b z i h)
        ∙ rUnitₖ ((2 + n) + i) _)

    times : (n : ℕ) {x : A.H 2} {y : A.H (2 + n)} → Represents 0 x → Represents n y →
      Represents (2 + n) (A.cupH⁺ 2 (2 + n) x y)
    times n (f , p , a) (g , q , b) = ((λ z → mul 2 (2 + n) (fst f z) (fst g z)) ,
      (cong (λ u → mul 2 (2 + n) u (fst g (pt U))) (snd f) ∙ mul-zero-left 2 (2 + n) _)) ,
      cong₂ (A.cupH⁺ 2 (2 + n)) p q ,
      (λ z → product 2 (2 + n) _ _ (a z) (b z))

private
  along : (n : ℕ) (x : M.H (2 + n)) → At.Represents X n x → At.Represents B n (Pair.pull (2 + n) x)
  along n x (f , p , e) = (f ∘∙ (snd , refl)) , cong (Pair.pull (2 + n)) p , (λ z → e (snd z))

  module G = ProjectivePairInduction.On At.Represents
    (λ x → At.base X x (Small.one x)) (λ x → At.base B x (Small.two x))
    (At.sum B) along At.times using (pair; single)
open G public using (single; pair)
