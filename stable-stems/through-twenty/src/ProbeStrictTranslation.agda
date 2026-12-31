{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeStrictTranslation where

-- Translate the integral coordinate, changing only the fifth
-- nullhomotopy. Extend this one track from the two axes.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)

private module WedgeSectionExtension where
  -- Extend a pair of boundary sections over the product. A chosen
  -- glue gives an actual extension. For a connected central fibre
  -- the existence of some such glue is automatic.
  open import Cubical.Foundations.HLevels hiding (extend)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Nat.Order using (_≤_)
  open import Cubical.HITs.Wedge.Base using (_⋁∙ₗ_; ⋁↪)
  open import Cubical.HITs.Pushout.Base using (inl; inr; push)
  open import Cubical.Homotopy.Connected using (isConnected; isConnectedFun≤; module elim)
  open import Cubical.Homotopy.BlakersMassey using (isConnected⋁↪)

  open import Cubical.Homotopy.Connected using (isConnectedPath)
  open import SyntheticGeometry.Cellular.HomotopyDimension using (inhabited)

  module On (Y Z : Pointed₀) (n m d : ℕ)
      (cy : isConnected (2 + n) (typ Y)) (cz : isConnected (2 + m) (typ Z))
      (bound : d ≤ suc m + suc n)
      (F : typ (Product∙ Y Z) → Type)
      (level : (x : typ (Product∙ Y Z)) → isOfHLevel d (F x))
      (a : (y : typ Y) → F (y , pt Z)) (b : (z : typ Z) → F (pt Y , z)) where
    R = Product∙ Y Z
    Glue = a (pt Y) ≡ b (pt Z)
    Extension = Σ[ h ∈ ((s : typ R) → F s) ]
      ((y : typ Y) → h (y , pt Z) ≡ a y) × ((z : typ Z) → h (pt Y , z) ≡ b z)

    private
      W = Y ⋁∙ₗ Z
      i : typ W → typ R
      i = ⋁↪ {A = Y} {B = Z}
      L : typ R → TypeOfHLevel ℓ-zero d
      L s = F s , level s
      section : Glue → (w : typ W) → fst (L (i w))
      section e (inl y) = a y
      section e (inr z) = b z
      section e (push tt j) = e j
      iso = elim.isIsoPrecompose i d L (isConnectedFun≤ d (suc m + suc n) i bound (isConnected⋁↪ cy cz))
    abstract
      extend : Glue → Extension
      extend e = Iso.inv iso (section e) , (λ y → funExt⁻ (Iso.sec iso (section e)) (inl y)) ,
        λ z → funExt⁻ (Iso.sec iso (section e)) (inr z)
      exists : isConnected 2 (F (pt R)) → T.∥ Extension ∥₁
      exists c = T.map extend (inhabited (isConnectedPath 1 c _ _))

open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import AdamsTerms using (H)
open import SuspendedProjectiveClass using (K)
open IsGroupHom

open import Cubical.Foundations.HLevels
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Homotopy.Connected using (isConnected)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.ZCohomology.Properties using (isConnectedKn)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (coordinates; module I)
import ProbeCoefficientAxis as Axis

import Cubical.ZCohomology.GroupStructure as Int
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedSubtr)
import ProbeUpperAlignment
import StablePrimitiveClass as Primitive

abstract
  plus : typ I.Z → typ I.Z → typ I.Z
  plus = Int._+ₖ_ {n = 63}
  neutral : (f : I.Z →∙ I.Z) (t : typ I.Z) → plus t (fst f (pt I.Z)) ≡ t
  neutral f t = cong (Int._+ₖ_ {n = 63} t) (snd f) ∙ Int.rUnitₖ 63 t
  neutral′ : (t : typ I.Z) → plus (pt I.Z) t ≡ t
  neutral′ = Int.lUnitₖ 63

module On (X : Pointed₀) (o : Observations X (coordinates P3)) where
  module A = Axis.Over X o using (module C; integral; axis-at)
  module C = A.C
  module S = ProbeUpperAlignment.On C.F.q using (part; slice)
  Y = C.next
  base : typ Y → typ X
  base y = fst (fst y)
  tag : typ Y → typ I.Z
  tag y = snd (fst y)
  inc : I.Z →∙ I.Z
  inc = (λ z → fst (fst A.axis-at z)) , cong fst (snd A.axis-at)
  add : typ I.Z → typ I.Z → typ I.Z
  add u z = plus u (fst inc z)
  pair : typ Y → typ I.Z → typ C.B
  pair y z = base y , add (tag y) z
  R = Product∙ Y I.Z
  Track : typ R → Type
  Track (y , z) = S.slice (5 , tt) (pair y z)

  private
    abstract
      level : (r : typ R) → isOfHLevel 64 (Track r)
      level r = isOfHLevelPath' 64 (hLevelEM ℤ/2 63) (fst C.F.q (pair (fst r) (snd r)) (5 , tt)) (pt (K 63))
      connected : isConnected 2 (Track (pt R))
      connected = isConnectedPath 2 (isConnectedSubtr 3 61 (isConnectedEM {G' = ℤ/2} 63)) (fst C.F.q (pair (pt Y) (pt I.Z)) (5 , tt)) (pt (K 63))

    unit : (y : typ Y) → pair y (pt I.Z) ≡ fst y
    unit y i = base y , neutral inc (tag y) i
    axis : (z : typ I.Z) → pair (pt Y) z ≡ fst (fst A.integral z)
    axis z i = pt X , neutral′ (fst inc z) i
    initial : (y : typ Y) → Track (y , pt I.Z)
    initial y = subst (S.slice (5 , tt)) (sym (unit y)) (S.part y (5 , tt))
    final : (z : typ I.Z) → Track (pt Y , z)
    final z = subst (S.slice (5 , tt)) (sym (axis z)) (S.part (fst A.integral z) (5 , tt))

  module With (cy : isConnected 43 (typ Y)) where
    module V = WedgeSectionExtension.On Y I.Z 41 62 64 cy (isConnectedKn 62) (41 , refl)
      Track level initial final using (Extension; exists)
    Choice = V.Extension
    abstract
      exists : T.∥ Choice ∥₁
      exists = V.exists connected
    module Given (r : Choice) where
      entry : (y : typ Y) (z : typ I.Z) (i : Fin 10) → S.slice i (pair y z)
      entry y z = λ where
        (0 , tt) → S.part y (0 , tt)
        (1 , tt) → S.part y (1 , tt)
        (2 , tt) → S.part y (2 , tt)
        (3 , tt) → S.part y (3 , tt)
        (4 , tt) → S.part y (4 , tt)
        (5 , tt) → fst r (y , z)
        (6 , tt) → S.part y (6 , tt)
        (7 , tt) → S.part y (7 , tt)
        (8 , tt) → S.part y (8 , tt)
        (9 , tt) → S.part y (9 , tt)
      act : typ Y → typ I.Z → typ Y
      act y z = pair y z , λ t i → entry y z i t

      private
        whole : (y : typ Y) (i : Fin 10) → PathP (λ t → S.slice i (unit y t))
          (entry y (pt I.Z) i) (S.part y i)
        whole y = λ where
          (0 , tt) → refl
          (1 , tt) → refl
          (2 , tt) → refl
          (3 , tt) → refl
          (4 , tt) → refl
          (5 , tt) → fst (snd r) y ◁ symP (subst-filler (S.slice (5 , tt)) (sym (unit y)) (S.part y (5 , tt)))
          (6 , tt) → refl
          (7 , tt) → refl
          (8 , tt) → refl
          (9 , tt) → refl
        edge : (z : typ I.Z) (i : Fin 10) → PathP (λ t → S.slice i (axis z t))
          (entry (pt Y) z i) (S.part (fst A.integral z) i)
        edge z = λ where
          (0 , tt) → λ j k → snd (snd A.axis-at (~ j)) k (0 , tt)
          (1 , tt) → λ j k → snd (snd A.axis-at (~ j)) k (1 , tt)
          (2 , tt) → λ j k → snd (snd A.axis-at (~ j)) k (2 , tt)
          (3 , tt) → λ j k → snd (snd A.axis-at (~ j)) k (3 , tt)
          (4 , tt) → λ j k → snd (snd A.axis-at (~ j)) k (4 , tt)
          (5 , tt) → snd (snd r) z ◁ symP (subst-filler (S.slice (5 , tt)) (sym (axis z)) (S.part (fst A.integral z) (5 , tt)))
          (6 , tt) → λ j k → snd (snd A.axis-at (~ j)) k (6 , tt)
          (7 , tt) → λ j k → snd (snd A.axis-at (~ j)) k (7 , tt)
          (8 , tt) → λ j k → snd (snd A.axis-at (~ j)) k (8 , tt)
          (9 , tt) → λ j k → snd (snd A.axis-at (~ j)) k (9 , tt)
      first : (y : typ Y) → act y (pt I.Z) ≡ y
      first y j = unit y j , λ t i → whole y i j t
      second : (z : typ I.Z) → act (pt Y) z ≡ fst A.integral z
      second z j = axis z j , λ t i → edge z i j t
      action : R →∙ Y
      action = (λ u → act (fst u) (snd u)) , first (pt Y)
      translate : {U : Pointed₀} → (U →∙ Y) → (U →∙ I.Z) → U →∙ Y
      translate f g = action ∘∙ ((λ x → fst f x , fst g x) , λ i → snd f i , snd g i)
      abstract
        effect : {U : Pointed₀} (f : U →∙ Y) (g : U →∙ I.Z) (d : ℕ)
          (h : 2 + d ≤ 105) (u : fst (H Y d)) →
          coHomFun∙ d (translate f g) u ≡ AbGroupStr._+_ (snd (H U d))
            (coHomFun∙ d f u) (coHomFun∙ d g (coHomFun∙ d A.integral u))
        effect {U} f g d h u = sym (N.compose both action u)
          ∙ cong (coHomFun∙ d both) (Split.combine (coHomFun∙ d action u) u (coHomFun∙ d A.integral u)
            (N.compose Split.l action u ∙ N.homotopy (action ∘∙ Split.l) (idfun∙ Y) first u ∙ N.identity Y u)
            (N.compose Split.r action u ∙ N.homotopy (action ∘∙ Split.r) A.integral second u))
          ∙ pres· (snd (coHomHom∙ d both)) (coHomFun∙ d Split.p u) (coHomFun∙ d Split.q (coHomFun∙ d A.integral u))
          ∙ cong₂ V₀._+_ (N.compose both Split.p u ∙ N.homotopy (Split.p ∘∙ both) f (λ _ → refl) u)
            (N.compose both Split.q (coHomFun∙ d A.integral u)
             ∙ N.homotopy (Split.q ∘∙ both) g (λ _ → refl) (coHomFun∙ d A.integral u))
          where
          both : U →∙ Product∙ Y I.Z
          both = (λ x → fst f x , fst g x) , λ i → snd f i , snd g i
          module N = Functor ℤ/2 d
          module V₀ = AbGroupStr (snd (H U d))
          module Split = Primitive.Split ℤ/2 d 41 62 {A = Y} {B = I.Z} cy (isConnectedKn 62) h
