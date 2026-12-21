{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthCellTest where

-- Propagate vanishing of the image on π₁₉. At the exceptional
-- sixteen-cell, lift a multiple of the identity on the quotient.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; suspFun∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemSeven.CircleExponents using (Exponent)
open import HigherStems.ScalarComposition using (degree; source-degree; pinchMultiple-class)
open import CellObstruction using (free)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import StemSeven.EtaPre using (module With)
import MooreIncidence
import CellExponent
open IsGroupHom

C = π'Gr 18 (S₊∙ 7)
Clear : Pointed₀ → Type₀
Clear X = (f : X →∙ S₊∙ 7) (x : π' 19 X) → isInKer (π'∘∙Hom 18 f) x

Cancel : Type₀
Cancel = (k : ℕ) (x : fst C) → pos (2 ^ k) ℤ[ C ]· x ≡ 1π' 19 → x ≡ 1π' 19

abstract
  move : {X Y : Pointed₀} → typ X ≃ typ Y → isConnected 2 (typ Y) → Clear Y → Clear X
  move {X} {Y} e c h = subst (λ Z → (z : Z) → Clear (Z , z)) (sym (ua e))
    (λ z → Tr.rec (isPropΠ λ _ → isPropΠ λ _ → ST.squash₂ _ _) (λ p → subst (λ u → Clear (typ Y , u)) p h)
      (fst (isConnectedPath 1 c (pt Y) z))) (pt X)

  natural : {X Y : Pointed₀} (i : X →∙ Y) (f : Y →∙ S₊∙ 7) →
    Clear X → (x : π' 19 X) → isInKer (π'∘∙Hom 18 f) (fst (π'∘∙Hom 18 i) x)
  natural i f h = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
    cong ST.∣_∣₂ (sym (∘∙-assoc f i u)) ∙ h (f ∘∙ i) ST.∣ u ∣₂

  carry : Cancel → {X Y : Pointed₀} (i : X →∙ Y) (k : ℕ) →
    Clear X → ((x : π' 19 Y) → isInIm (π'∘∙Hom 18 i) (pos (2 ^ k) ℤ[ π'Gr 18 Y ]· x)) →
    Clear Y
  carry cancel i k h liftᵢ f x = cancel k _ (sym (homPresℤ· (π'∘∙Hom 18 f) x (pos (2 ^ k)))
    ∙ T.rec (ST.squash₂ _ _) (λ { (v , t) → cong (fst (π'∘∙Hom 18 f)) (sym t) ∙ natural i f h v }) (liftᵢ x))

module Exceptional {X : Pointed₀} (c : isConnected 10 (typ X))
    (a : S₊∙ 15 →∙ X) (low : Exponent 16 (π'Gr 14 X)) where
  module A = CellExponent.At {X} 8 (fst a) (isConnectedSubtr 8 2 c)
  module B = A.Exact 18 9 11 refl c
    (inrConnected 12 (λ _ → tt) (fst a) (isConnected→isConnectedFun 12
      (isConnectedSubtr 12 4 (sphereConnected 15)))) (snd a)
  open A using (Y; q)
  open B using (top; G)
  private
    module V = GroupStr (snd G)
    W = π'Gr 18 (S₊∙ 16)
    module U = GroupStr (snd W)
    module Z = GroupStr (snd C)
    d = degree 14 16
    abstract
      normal : ST.∣ suspFun∙ (fst d) ∣₂ ≡ pos 16 ℤ[ π'Gr 15 (S₊∙ 16) ]· ST.∣ idfun∙ (S₊∙ 16) ∣₂
      normal = cong ST.∣_∣₂ (With.to-normal d)
        ∙ cong (fst E) (sym (pinchMultiple-class 14 16 (idfun∙ _)))
        ∙ homPresℤ· E ST.∣ idfun∙ (S₊∙ 15) ∣₂ (pos 16)
        ∙ cong (pos 16 ℤ[ π'Gr 15 (S₊∙ 16) ]·_)
          (cong ST.∣_∣₂ (sym (With.to-normal (idfun∙ (S₊∙ 15))) ∙ identity))
        where
        E : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr 14 (S₊∙ 15)) (π'Gr 15 (S₊∙ 16))
        E = suspMapπ'Hom {A = S₊∙ 15} 14
        identity : With.straight (idfun∙ (S₊∙ 15)) ≡ idfun∙ (S₊∙ 16)
        identity i .fst north = north
        identity i .fst south = south
        identity i .fst (merid z j) = merid z j
        identity i .snd = refl
    module Comparison (b : typ X) (p : (x : S₊ 15) → fst a (fst d x) ≡ b) where
      section : S₊∙ 16 →∙ Y
      fst section north = P.inl tt
      fst section south = P.inr b
      fst section (merid x i) = (P.push (fst d x) ∙ cong P.inr (p x)) i
      snd section = refl

      over : q ∘∙ section ≡ suspFun∙ (fst d)
      fst (over i) north = north
      fst (over i) south = south
      fst (over i) (merid x j) = (cong-∙ (fst q) (P.push (fst d x)) (cong P.inr (p x))
        ∙ sym (rUnit (merid (fst d x)))) i j
      snd (over i) = sym (rUnit refl) i

      s = π'∘∙Hom 18 section
      abstract
        scale : (x : fst W) → fst top (fst s x) ≡ pos 16 ℤ[ W ]· x
        scale x = agrees x ∙ MooreIncidence.Action.scale 14 17 (11 , refl)
          (suspFun∙ (fst d)) (pos 16 , refl , normal) x
          where
          agrees : (x : fst W) → fst top (fst s x) ≡ fst (π'∘∙Hom 18 (suspFun∙ (fst d))) x
          agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ v → cong ST.∣_∣₂
            (sym (∘∙-assoc q section v) ∙ cong (_∘∙ v) over)

        clear : Cancel → Clear X → Clear (S₊∙ 16) → Clear Y
        clear cancel lo hi f x = cancel 4 _ (sym (homPresℤ· h x (pos 16)) ∙ sym same ∙
          T.rec (ST.squash₂ _ _) (λ { (v , p) → cong (fst h) (sym p) ∙ natural B.i f lo v })
            (B.kernel diff zero))
          where
          h : Cubical.Algebra.Group.Morphisms.GroupHom G C
          h = π'∘∙Hom 18 f
          v : fst G
          v = fst s (fst top x)
          diff : fst G
          diff = (pos 16 ℤ[ G ]· x) V.· V.inv v
          zero : isInKer top diff
          zero = pres· (snd top) _ _ ∙ cong₂ U._·_ (homPresℤ· top x (pos 16) ∙ sym (scale _))
            (presinv (snd top) v) ∙ U.·InvR _
          same : fst h diff ≡ fst h (pos 16 ℤ[ G ]· x)
          same = pres· (snd h) _ _ ∙ cong (fst h (pos 16 ℤ[ G ]· x) Z.·_)
            (presinv (snd h) v ∙ cong Z.inv (natural section f hi _) ∙ GroupTheory.inv1g C) ∙ Z.·IdR _

  abstract
    clear : Cancel → Clear X → Clear (S₊∙ 16) → Clear Y
    clear cancel lo hi f x = T.rec (ST.squash₂ _ _)
      (λ { (b , t) → Comparison.clear b (funExt⁻ t) cancel lo hi f x })
      (free (a ∘∙ d) (source-degree 14 16 a ∙ low ST.∣ a ∣₂))
