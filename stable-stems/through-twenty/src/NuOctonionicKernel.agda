{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuOctonionicKernel where

-- For a suspended involution b on S¹⁵, ν₅ kills W₈ b.
-- In the octonionic splitting the upper term 2b vanishes.
-- The other term uses the divisibility of 3ν₅Eδ by six.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.Base using (GroupStr)
open import StemThree.TwoPrimaryReadout using (multiply)
open import LowProducts using (ν)
open import TenthSuspensions using (A)

private module NuDeltaMultiple where
  -- The composite ν₅ Eδ has even double suspension. The kernel of
  -- that double suspension is killed by 3.
  open import Cubical.Foundations.Pointed using (_∘∙_)
  open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; π'-comm; 1π')
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import BS3OctonionicProjection using (projection; spherical)
  open import StableStems.SeventhRange using (projection-stabilizes) renaming (projection to σ)
  open import StableStems.Range using (module Stem)
  open import SuspensionComposition using (iterate; module Post)
  open import OctonionicSquare using (δ)
  open import TenthDescent using (to-seven; onto-seven)
  open import JamesOddLower using (triple-kernel)
  import StemSeven.NormalForm
  open S using (∣_∣₂)
  open IsGroupHom

  x = ∣ ν 2 ∘∙ σ 1 ∣₂
  z = fst (π'∘∙Hom 14 (ν 0)) (fst (iterate 13 6 1) δ)

  private
    module Carry = StemSeven.NormalForm.On projection spherical using (read-carry)
    module U = GroupStr (snd (A 5))
    module V = GroupStr (snd (A 7))
    triple = Torsion.scale (A 5) (π'-comm 13 {A = S₊∙ 5}) 3
    abstract
      carry : fst (iterate 13 6 3) δ ≡ pos 2 ℤ[ Stem.G 7 1 ]· ∣ σ 1 ∣₂
      carry = cong (fst (iterate 15 8 1)) Carry.read-carry
        ∙ homPresℤ· (iterate 15 8 1) ∣ σ 0 ∣₂ (pos 2)
        ∙ cong (pos 2 ℤ[ Stem.G 7 1 ]·_) (projection-stabilizes 1)

      even : fst to-seven z ≡ pos 2 ℤ[ A 7 ]· x
      even = Post.natural 14 7 4 (ν 0) 2 (fst (iterate 13 6 1) δ)
        ∙ cong (fst (π'∘∙Hom 16 (ν 2))) carry ∙ homPresℤ· (π'∘∙Hom 16 (ν 2)) ∣ σ 1 ∣₂ (pos 2)

      compare : (y : fst (A 5)) → fst to-seven z ≡ fst to-seven y → fst triple z ≡ fst triple y
      compare y p = GroupTheory.·CancelR (A 5) (U.inv (fst triple y))
        (cong (fst triple z U.·_) (sym (presinv (snd triple) y))
          ∙ sym (pres· (snd triple) z (U.inv y))
          ∙ triple-kernel _ (pres· (snd to-seven) z (U.inv y)
            ∙ cong₂ V._·_ p (presinv (snd to-seven) y) ∙ V.·InvR _)
          ∙ sym (U.·InvR _))

  abstract
    triple-lift : (w : fst (A 5)) → fst to-seven w ≡ x → fst triple z ≡ pos 6 ℤ[ A 5 ]· w
    triple-lift w p = compare (pos 2 ℤ[ A 5 ]· w) (even ∙ cong (pos 2 ℤ[ A 7 ]·_) (sym p)
        ∙ sym (homPresℤ· to-seven w (pos 2))) ∙ sym (multiply (A 5) w 3 2)

    six : T.∥ Σ[ w ∈ fst (A 5) ] pos 3 ℤ[ A 5 ]· z ≡ pos 6 ℤ[ A 5 ]· w ∥₁
    six = T.map (λ { (w , t) → w , triple-lift w t }) (onto-seven x)

open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_; ∘∙-assoc)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (inverse)
open import StemSeven.Projection using (D₇)
open import HopfLiftDesuspension using (suspend-composite-at)
open import OctonionicSquare using (δ; module On)
open import ThreeByThree using (send; Period)
open NuDeltaMultiple using (z; six)
import OctonionicSplitting
import OctonionicTrace
import StemSeven.EtaPre as Pre
import StemSeven.Signs
open S using (∣_∣₂)
open IsGroupHom

module At (m : ℕ) where
  module O = OctonionicTrace.At m using (A₈; E₇; P; U; put; step)
  G = π'Gr (suc m) (S₊∙ 5)
  post = π'∘∙Hom (suc m) (ν 0)
  act = compGroupHom O.E₇ post
  private module U = GroupStr (snd O.A₈)
  private module D = StemSeven.Signs.At G using (map; reverse; zero)

  module Over (g : S₊∙ (suc m) →∙ S₊∙ 14) (k : Period 2 O.U (On.top m g)) where
    module V = On m g using (bottom; coordinates; top)
    x = suspMap m g
    u = Pre.With.At.by g (S₊∙ 5)
    abstract
      slide : fst act (V.bottom) ≡ fst u z
      slide = at δ
        where
        at : (d : fst D₇) → fst act (S.map (_∘∙ g) d) ≡
          fst u (fst (π'∘∙Hom 14 (ν 0)) (fst (suspMapπ'Hom 13) d))
        at = S.elim (λ _ → S.isSetPathImplicit) λ f →
          cong (fst (π'∘∙Hom (suc m) (ν 0))) (cong ∣_∣₂ (suspend-composite-at 13 m f g))
            ∙ cong ∣_∣₂ (sym (∘∙-assoc (ν 0) (suspMap 13 f) x))

      order : (w : fst (A 5)) → Period 2 G (fst u w)
      order = S.elim (λ _ → S.isSetPathImplicit) λ f →
        send {n = 2} (π'∘∙Hom (suc m) f) V.top k

      triple : Period 3 G (fst u z)
      triple = T.rec (S.squash₂ _ _) (λ { (w , t) → sym (homPresℤ· u z (pos 3))
        ∙ cong (fst u) t ∙ homPresℤ· u w (pos 6) ∙ multiply G (fst u w) 3 2
        ∙ cong (pos 3 ℤ[ G ]·_) (order w) ∙ rUnitℤ· G (pos 3) }) six

      bottom : isInKer act (V.bottom)
      bottom = slide ∙ sym (snd (inverse 2 3 1 1 refl) G (fst u z) (order z))
        ∙ cong (pos 1 ℤ[ G ]·_) triple ∙ rUnitℤ· G (pos 1)

      square : isInKer post (fst O.P V.top)
      square = D.zero (D.reverse (D.map post V.coordinates))
        (cong (fst post) (OctonionicSplitting.formula m (pos 2 ℤ[ O.U ]· V.top) (GroupStr.inv (snd (π'Gr m (S₊∙ 7))) V.bottom)
          ∙ cong (U._· fst O.E₇ (GroupStr.inv (snd (π'Gr m (S₊∙ 7))) V.bottom)) (cong (fst O.put) k ∙ pres1 (snd O.put)) ∙ U.·IdL _)
          ∙ presinv (snd act) V.bottom ∙ cong (GroupStr.inv (snd G)) bottom ∙ GroupTheory.inv1g G)

  abstract
    kills : isSurjective O.step → (t : fst O.U) → Period 2 O.U t → isInKer post (fst O.P t)
    kills onto t k = T.rec (S.squash₂ _ _) (λ { (v , e) →
      cong (fst (compGroupHom O.P post)) (sym e) ∙ below v (subst (Period 2 O.U) (sym e) k) }) (onto t)
      where
      below : (v : fst (π'Gr m (S₊∙ 14))) → Period 2 O.U (fst O.step v) → isInKer post (fst O.P (fst O.step v))
      below = S.elim (λ _ → isProp→isSet (isPropΠ (λ _ → S.squash₂ _ _))) Over.square
