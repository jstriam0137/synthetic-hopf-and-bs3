{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifteenBinaryEstimate where

-- The binary upper bound in degree fifteen. The two adjacent
-- observation counts are 512 and 32. The known order four one
-- degree lower leaves at most 4·512/32 = 64 classes.

open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)

private module ExactIndex where
  -- Read the integral inequality k·c = m·d as a bound by m.
  -- FiniteStem.Cancel is applied just once, to a direct product.
  open import Cubical.Data.Nat using (ℕ; suc; ·-identityˡ) renaming (_·_ to _*_)
  open import Cubical.Data.Fin.Base using (Fin; fzero)
  open import Cubical.Data.Fin.Properties using (isContrFin1)
  open import Cubical.Data.Sigma using (_×_; ≡-×; Σ≡Prop)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.Subgroup using (imGroup)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
  open import StemThree.FiniteFamilyBound using (ImageBound; Labels; Bound; finite-choice)
  open import FiniteStem using (module Cancel)
  open import ExactAccounting using (Estimate; tag)

  module Read {A G : Group₀} (f : GroupHom A G) (d : ℕ) where
    private
      Image = imGroup f
      P = DirProd Image (ℤGroup/ suc d)
      proj : GroupHom P Image
      proj = fst , makeIsGroupHom (λ _ _ → refl)

      abstract
        bound : {n : ℕ} → ImageBound n (tag f (suc d)) → Bound n (fst P)
        bound {n} small l x = T.rec T.squash₁ step
          (finite-choice (λ j → snd (fst (x j))))
          where
          step : ((j : Fin l) → Σ[ a ∈ fst A ] fst f a ≡ fst (fst (x j))) →
            T.∥ Labels n x ∥₁
          step u = T.map (λ { (c , h) → c , λ i j p →
            ≡-× (Σ≡Prop (λ _ → T.squash₁)
              (sym (snd (u i)) ∙ cong fst (h i j p) ∙ snd (u j))) (cong snd (h i j p)) })
            (small l (λ j → fst (u j) , snd (x j)))

    abstract
      cancel : (m : ℕ) → ImageBound (m * suc d) (tag f (suc d)) → ImageBound m (fst f)
      cancel m small l x = T.map (λ { (c , h) → c , λ i j t → cong fst (h i j t) })
        (Cancel.cancel m d proj (λ a → T.∣ (a , fzero) , refl ∣₁)
          (λ j → GroupStr.1g (snd Image) , j) (λ i j p → cong snd p) (λ _ → refl)
          (bound small) l (λ j → fst f (x j) , T.∣ x j , refl ∣₁))

      conclude : (B : Group₀) (k c m : ℕ) → k * c ≡ m * suc d →
        Bound k (fst B) → Estimate f B c (suc d) → ImageBound m (fst f)
      conclude B k c m eq lower result = cancel m
        (subst2 (λ n w → ImageBound n (tag f w)) eq (·-identityˡ (suc d))
          (result k 1 (λ l x → T.map
            (λ { (a , h) → a , λ i j p → ≡-× (h i j p) (isContr→isProp isContrFin1 _ _) })
            (lower l (λ i → fst (x i))))))

open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using
  (GroupEquiv→GroupHom; invGroupEquiv; compGroupHom)
open import StableStems.Range using (module Stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (ImageBound; Bound; image-via)
open import StemThree.BoundTransfers using (group-equiv-bound; fin-bound)
open import CyclicKernel using (product)
open import TowerEstimate using (Separated)
open import SeparatedQuotients using (dyadic; bounded)
open import DyadicPowers using (module Op)
open import ThroughTwenty using (count15)

import ThirteenComplete
import FourteenStable

private
  A = Stem.G 13 31
  B = Stem.G 14 30
  X = Stem.G 15 29
  module H = GroupStr (snd A)
  module C = Chart 2 A (ThirteenComplete.stable 31)

  abstract
    odd : Op.Odd A
    odd x q = sym (H.·IdR x) ∙ cong (x H.·_) (sym (cong (x H.·_) (H.·IdR x) ∙ q))
      ∙ C.period x

    four : Bound 4 (fst B)
    four = group-equiv-bound (FourteenStable.Sphere.equivalence 30) (product (fin-bound 2) (fin-bound 2))

abstract
  high : {G : Group₀} (f : GroupHom X G) → Separated f → ImageBound 64 (fst f)
  high f d = ExactIndex.Read.conclude f 31 B 4 512 64 refl four (count15 f d odd)

  along : {U G : Group₀} (e : GroupEquiv U X) (f : GroupHom U G) →
    Separated f → ImageBound 64 (fst f)
  along {U} {G} e f d = image-via (fst f) (fst g) (λ x → T.∣ fst (fst e) x , cong (fst f) (retEq (fst e) x) ∣₁)
    (high g (λ j → d (compGroupHom j back)))
    where
    back : GroupHom X U
    back = GroupEquiv→GroupHom (invGroupEquiv e)
    g : GroupHom X G
    g = compGroupHom back f

  at-base : {G : Group₀} (f : GroupHom (Stem.G 15 0) G) → Separated f → ImageBound 64 (fst f)
  at-base = along (Stem.stabilize 15 29)

  quotient : {D : Group₀} (r : ℕ) (f : GroupHom (Stem.G 15 0) D) →
    ((x : fst (Stem.G 15 0)) → dyadic D r (fst f x) ≡ Op.1g D) → ImageBound 64 (fst f)
  quotient r f h = at-base f (bounded r f h)
