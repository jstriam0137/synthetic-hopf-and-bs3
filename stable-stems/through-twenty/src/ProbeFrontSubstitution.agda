{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFrontSubstitution where

-- The free-coordinate comparison and the admissible changes of
-- frame both preserve the degree-54 coefficient on the v axis.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM; isConnectedEM)
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙; SqRed⁺)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)

private module ProbeFrontSilent where
  -- The free v coefficient vanishes on every class pulled back along
  -- y = Sq¹v, even for an unpointed representative.
  open IsGroupHom

  open import SteenrodChains using (shift)

  open import PointwiseAdem using (E)
  open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
  import ProbeProjectiveCoordinates as Dual
  open import TowerProbe using (G; iv)
  open import Cubical.Homotopy.Connected using (isConnected)
  open import HopfInvariantOne.SteenrodSource.Cubical.Homotopy.Connected using (isConnected→∙)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
  import SteenrodDataInduction
  open import SteenrodCoefficient using (module Window)
  import EMTrackClass

  module Two where
    module A = Window 51 2 using (on-point)
    module D = SteenrodDataInduction.In 51 2 (49 , refl) ((tt , refl , refl) , tt) using (module For)
    module F = AbGroupStr (snd (H (K 52) 54))
    module For (P : fst (H (K 52) 54) → Type) (z : P F.0g)
        (plus : (x y : fst (H (K 52) 54)) → P x → P y → P (x F.+ y)) where
      module L = D.For P z plus using (induce)
      abstract
        induce : P ∣ (Sq⁺∙ 52 2 ∘∙ (idfun∙ (K 52))) ∣₂ →
          (x : fst (H (K 52) 54)) → P x
        induce a2 = L.induce
          (subst P (sym (sym (A.on-point (2 ∷ []) refl) ∙ transportRefl ∣ (Sq⁺∙ 52 2 ∘∙ (idfun∙ (K 52))) ∣₂)) a2 , tt)

  sq = Sq⁺∙ 51 1
  module D = EMTrackClass.At ℤ/2 53 using (class; pointed; natural)

  private
    module A = Dual.V using (χ; module E)
    a = compGroupHom (coHomHom∙ 54 sq) A.χ
    zero : fst (H (K 52) 54) → Type
    zero z = fst a z ≡ false
    abstract
      base : fst A.χ (SqRed⁺ 52 2 (SqRed⁺ 51 1 Dual.u51)) ≡ false
      base = cong (fst A.χ) (sym (transportRefl (SqRed⁺ 52 2 (SqRed⁺ 51 1 Dual.u51))))
        ∙ A.E.project (2 ∷ 1 ∷ []) refl ∙ A.E.compute 3 (2 ∷ 1 ∷ []) tt

      vanish : (z : fst (H (K 52) 54)) → zero z
      vanish = Two.For.induce zero (pres1 (snd a)) (λ x y p q →
        pres· (snd a) x y ∙ cong₂ (AbGroupStr._+_ (snd Scalars)) p q)
        (cong (fst A.χ) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 54) refl)) ∙ base)

  abstract
    silent : (f : typ G → E 54) (b : E 52 → E 54) →
      ((z : E 51) → f (fst iv z) ≡ b (Sq⁺ 51 1 z)) → fst Dual.s (D.class G f) ≡ false
    silent f b p = cong (fst A.χ) (sym (D.natural iv f) ∙ cong (D.class (K 51)) (funExt p)
      ∙ D.natural sq b) ∙ vanish (D.class (K 52) b)

    thin : {X : Pointed₀} → isConnected 56 (typ X) →
      (f : typ X → E 54) (x : typ X) → f x ≡ f (pt X)
    thin {X} c f x = cong (λ j → fst j x)
      (isConnected→∙ {A = X} {B = E 54 , f (pt X)} 56 0 c (hLevelEM ℤ/2 54) (f , refl) (const∙ _ _))

open import Cubical.Data.Nat using (zero)
open IsGroupHom

open import ProbeFrontCore using (L; module At-point)

import LoopFamilyReadout as F
open import PointwiseAdem using (E)
open import HopfInvariantOne.SteenrodSource.SqExtended using (Sq⁺)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
import ProbeProjectiveCoordinates as Dual
open import TowerProbe using (G; iv; x; v)
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
import ProbeTopMismatch as T₀
import EMTrackClass
open import TowerProbeComparison using (entry)
open import MarkedProbeRows using (module A)
import ProbeFrontIntegral as R
private module S = ProbeFrontSilent using (silent; thin)
open import ProbeFrontIdentity using (word)
open import R43Fold using (scale)
Move₀ = Bool × Bool × (E 51 → E 58)

frame : typ G → typ L
frame g = fst (entry 3) g , fst (entry 4) g , fst (entry 5) g , fst (entry 6) g , fst T₀.down (fst A.high g)
turn : Move₀ → (g : typ G) → frame g ≡ frame g
turn m g = At-point.shift (frame g) (0ₖ 50 , scale 51 (fst x g) (fst m) ,
  scale 52 (Sq⁺ 51 1 (fst v g)) (fst (snd m)) , snd (snd m) (fst v g))

module D = EMTrackClass.At ℤ/2 53 using (class; δ; prefix; suffix; module On)
module C = D.On G using (difference; Track; before; after; sum)

private
  x₀ = fst x (pt G)
  target : E 52 → typ L
  target y = x₀ , y , 0ₖ 53 , 0ₖ 59 , pt T₀.A
  shift : (m : Move₀) (y : E 52) → target y ≡ target y
  shift m y = At-point.shift (target y)
    (0ₖ 50 , scale 51 x₀ (fst m) , scale 52 y (fst (snd m)) , 0ₖ 58)

abstract
  front : (f : typ L → E 54) → fst Dual.s (D.class G (λ g → f (frame g))) ≡ false
  front f = S.silent (λ g → f (frame g)) (λ y → f (target y)) go
    where
    go : (z : E 51) → f (frame (fst iv z)) ≡ f (target (Sq⁺ 51 1 z))
    go z = S.thin {T₀.A} (isConnectedSubtr 56 5 T₀.connected)
      (λ a → f (x₀ , Sq⁺ 51 1 z , 0ₖ 53 , Sq⁺ 51 8 z , a)) (At-point.rest (frame (fst iv z)))
      ∙ S.thin {K 59} (isConnectedSubtr 56 4 (isConnectedEM 59))
        (λ t → f (x₀ , Sq⁺ 51 1 z , 0ₖ 53 , t , pt T₀.A)) (Sq⁺ 51 8 z)

  bridge : (f : typ R.Z → E 54) → fst Dual.s (D.class G (λ g → f (fst R.sub g))) ≡ false
  bridge f = S.silent (λ g → f (fst R.sub g)) (λ y → f (pt G , y)) (λ z → refl)

  movement : (m : Move₀) → fst Dual.s (D.class G (λ g → D.δ refl (cong word (turn m g)))) ≡ false
  movement m = S.silent (λ g → D.δ refl (cong word (turn m g)))
    (λ y → D.δ refl (cong word (shift m y))) (λ z → refl)
