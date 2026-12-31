{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiveConeGaps where

-- Four further cohomology gaps above the mod-five cone for
-- arbitrary coefficients, using its Moore skeleton.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)

private module ConeGap where
  -- The two groups preceding a cofiber term control a gap
  -- throughout the Blakers–Massey range.
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Nat.Order using (_≤_)
  import Cubical.HITs.PropositionalTruncation as T
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Group.Base using (π'; 1π')
  import ConeEdge

  module At {A B : Pointed₀} (a b : ℕ) (f : A →∙ B)
    (c : isConnected (suc a) (typ A)) (d : isConnectedFun (suc b) (fst f)) where
    module E = ConeEdge.At a b f c d

    abstract
      gap : (n : ℕ) → suc n + 1 ≤ a + b → isContr (π' (suc n) A) →
        isContr (π' (2 + n) B) → isContr (π' (2 + n) E.Y)
      gap n r u v = 1π' _ , λ y → T.rec (S.squash₂ _ _) (λ { (x , t) →
        sym (IsGroupHom.pres1 (snd (E.L.A→B (suc n)))) ∙ cong (fst (E.L.A→B (suc n)))
          (isContr→isProp v _ x) ∙ t })
        (E.In.lifts n r (λ x _ → isContr→isProp u x _) y)

open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.Data.Nat
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import StemSeven.NineRunExcision using (move-exp)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Cyclic120 using (module Chart)
open import HigherStems.ScalarComposition using (source-degree)
open import TripleCriterion using (higher)
open import CellObstruction using (pointed)
open import FiveHopfCone
import FiveConeClearance as M

import EnhancedDegrees as Degrees
import MooreOrientation
import MooreCyclic
import MooreGap
import LongMoorePairs
open IsGroupHom

private
  module A = ConeGap.At 21 20 μ∙ bottom fibres
  module B = MooreGap.At 19 5 22 (16 , refl) (15 , refl) (16 , refl) (15 , refl) using (gap)
  module H = MooreGap.At 19 5 23 (15 , refl) (14 , refl) (15 , refl) (14 , refl) using (gap)
  module I₄ = MooreGap.At 19 5 24 (14 , refl) (13 , refl) (14 , refl) (13 , refl) using (gap)
  module N = MooreCyclic.Model 19 5 using (Y; g; mark)
  module D = MooreGap.At 19 5 21 (17 , refl) (16 , refl) (17 , refl) (16 , refl) using (gap)
  w = j ∘∙ ι
  shift : A.E.Y ≡ T
  fst (shift i) = typ T
  snd (shift i) = snd A.E.j (~ i)

  abstract
    nullK : (n : Cubical.Data.Nat.ℕ) → isConnected 23 (typ (S₊∙ n)) → isContr (π' n K)
    nullK n a = 1π' n , ST.elim (λ _ → ST.isSetPathImplicit) λ f → sym (pointed f
      PT.∣ pt K , funExt (λ z → cong (Tr.rec (Tr.isOfHLevelTrunc 23) (fst f))
        (isContr→isProp a Tr.∣ z ∣ₕ Tr.∣ pt (S₊∙ n) ∣ₕ) ∙ snd f) ∣₁)

    gap : isContr (π' 24 N.Y)
    gap = D.gap 2 24 (inverse 5 2 3 1 refl) (inverse 24 5 5 1 refl)
      (Degrees.second 17) (Degrees.third 16)

    gap₂ : isContr (π' 25 N.Y)
    gap₂ = B.gap 24 1 (inverse 5 24 4 19 refl) (inverse 1 5 1 4 refl)
      (Degrees.third 16) (Degrees.fourth 15)

    gap₃ : isContr (π' 26 N.Y)
    gap₃ = H.gap 1 1 (inverse 5 1 1 0 refl) (inverse 1 5 1 4 refl)
      (Degrees.fourth 15) (Degrees.fifth 14)

    gap₄ : isContr (π' 27 N.Y)
    gap₄ = I₄.gap 1 2 (inverse 5 1 1 0 refl) (inverse 2 5 1 2 refl)
      (Degrees.fifth 14) (Degrees.sixth 13)

    moore : (n : Cubical.Data.Nat.ℕ) → isContr (π' (Cubical.Data.Nat.suc n) N.Y) →
      isContr (π' (Cubical.Data.Nat.suc n) M.X)
    moore n h = 1π' _ , λ x → PT.rec (ST.squash₂ _ _) (λ e →
      sym (move-exp n 1 (invEquiv e)
        (isConnectedSubtr 2 3 (LongMoorePairs.bottom 16 (fst N.g))) (pt N.Y)
        (λ _ → isContr→isProp h _ _) (pt M.X) x) ∙ GroupStr.·IdR (snd (π'Gr n M.X)) x)
      (MooreOrientation.At.orient 20 4 N.g N.mark)

    lifts : PT.∥ w ∘∙ M.d ≡ const∙ _ T ∥₁
    lifts = Iso.fun ST.PathIdTrunc₀Iso
      (source-degree 20 5 w ∙ Chart.period 4 _ chart ST.∣ w ∣₂)

abstract
  twenty-five : isContr (π' 25 T)
  twenty-five = subst (λ Y → isContr (π' 25 Y)) shift (A.gap 23 (16 , refl)
    (nullK 24 (isConnectedSubtr 23 2 (sphereConnected 24)))
    (nullK 25 (isConnectedSubtr 23 3 (sphereConnected 25))))

  twenty-six : isContr (π' 26 T)
  twenty-six = subst (λ Y → isContr (π' 26 Y)) shift (A.gap 24 (15 , refl)
    (nullK 25 (isConnectedSubtr 23 3 (sphereConnected 25)))
    (nullK 26 (isConnectedSubtr 23 4 (sphereConnected 26))))

  twenty-seven : isContr (π' 27 T)
  twenty-seven = subst (λ Y → isContr (π' 27 Y)) shift (A.gap 25 (14 , refl)
    (nullK 26 (isConnectedSubtr 23 4 (sphereConnected 26)))
    (nullK 27 (isConnectedSubtr 23 5 (sphereConnected 27))))

  twenty-eight : isContr (π' 28 T)
  twenty-eight = subst (λ Y → isContr (π' 28 Y)) shift (A.gap 26 (13 , refl)
    (nullK 27 (isConnectedSubtr 23 5 (sphereConnected 27)))
    (nullK 28 (isConnectedSubtr 23 6 (sphereConnected 28))))

private
  module At (q : w ∘∙ M.d ≡ const∙ _ T) where
    module E = M.Over T connected chart next w (sym mark) high q
    module R = ConeGap.At 21 20 E.include M.connected
      (isConnectedFunCancel' (fst E.include) (λ _ → tt) 21
        (isConnected→isConnectedFun 22 connected)
        (isConnected→isConnectedFun 21 (isConnectedSubtr 21 1 M.connected))) using (gap)
    abstract
      clearance : isConnected 27 (typ E.C.Y)
      clearance = higher E.C.Y 24 (E.clearance₂ last)
        (R.gap 23 (16 , refl) (moore 23 gap) twenty-five)

      clearance₂ : isConnected 28 (typ E.C.Y)
      clearance₂ = higher E.C.Y 25 clearance (R.gap 24 (15 , refl) (moore 24 gap₂) twenty-six)

      clearance₃ : isConnected 29 (typ E.C.Y)
      clearance₃ = higher E.C.Y 26 clearance₂ (R.gap 25 (14 , refl) (moore 25 gap₃) twenty-seven)

      clearance₄ : isConnected 30 (typ E.C.Y)
      clearance₄ = higher E.C.Y 27 clearance₃ (R.gap 26 (13 , refl) (moore 26 gap₄) twenty-eight)

abstract
  clear : (A : AbGroup ℓ-zero) → isContr (ST.∥ T →∙ EM∙ A 25 ∥₂)
  clear A = PT.rec isPropIsContr (λ q → At.E.Maps.vanishes q 26 (At.clearance q) (EM∙ A 25)
    (isConnectedSubtr 24 2 (isConnectedEM {G' = A} 25)) (hLevelEM A 25)) lifts

  clear₂ : (A : AbGroup ℓ-zero) → isContr (ST.∥ T →∙ EM∙ A 26 ∥₂)
  clear₂ A = PT.rec isPropIsContr (λ q → At.E.Maps.vanishes q 27 (At.clearance₂ q) (EM∙ A 26)
    (isConnectedSubtr 24 3 (isConnectedEM {G' = A} 26)) (hLevelEM A 26)) lifts

  clear₃ : (A : AbGroup ℓ-zero) → isContr (ST.∥ T →∙ EM∙ A 27 ∥₂)
  clear₃ A = PT.rec isPropIsContr (λ q → At.E.Maps.vanishes q 28 (At.clearance₃ q) (EM∙ A 27)
    (isConnectedSubtr 24 4 (isConnectedEM {G' = A} 27)) (hLevelEM A 27)) lifts

  clear₄ : (A : AbGroup ℓ-zero) → isContr (ST.∥ T →∙ EM∙ A 28 ∥₂)
  clear₄ A = PT.rec isPropIsContr (λ q → At.E.Maps.vanishes q 29 (At.clearance₄ q) (EM∙ A 28)
    (isConnectedSubtr 24 5 (isConnectedEM {G' = A} 28)) (hLevelEM A 28)) lifts
