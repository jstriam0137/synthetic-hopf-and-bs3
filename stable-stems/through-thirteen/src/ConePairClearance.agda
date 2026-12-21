{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConePairClearance where

-- Lifting twice the identity through the eighteen-cell removes its
-- contribution after mapping to the cone, because π₁₈(Cν) vanishes.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq)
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
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import StemSeven.CircleExponents using (Exponent)
open import HigherStems.ScalarComposition using (degree; source-degree; pinchMultiple-class)
open import CellObstruction using (free)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import StemSeven.EtaPre using (module With)
import MooreIncidence
import CellExponent
open IsGroupHom
open import StemThree.TwoPrimaryReadout using (multiply)

open import NuConeExact using (Cν; inc) renaming (Cone to C)
open import LowProducts using (ν)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StemSeven.Cyclic120 using (module Chart)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import Cubical.Foundations.Pointed.Properties using (constantPointed≡)
import SuspendedClasses

private
  module A = Chart 23 (π'Gr 17 (S₊∙ 15)) (third-stem 10)
  enter = π'∘∙Hom 17 inc

  abstract
    connected : isConnectedFun 19 (fst inc)
    connected = inrConnected 19 (λ _ → tt) (fst (ν 10))
      (isConnected→isConnectedFun 19 (sphereConnected 18))
    small : isConnected 3 (typ Cν)
    small = isConnectedFun→isConnected 3 (isConnectedFunCancel (fst inc) (λ _ → tt) 2 (isConnectedFunSubtr 2 17 _ connected) (isConnected→isConnectedFun 3 (isConnectedSubtr 3 13 (sphereConnected 15))))

    dies : fst enter A.generator ≡ 1π' 18
    dies = cong (fst enter) (third-stem-at-one 10)
      ∙ SuspendedClasses.pointed small (inc ∘∙ ν 10) (const∙ _ _)
        (funExt λ z → sym (P.push z))

    killed : (x : π' 18 (S₊∙ 15)) → fst enter x ≡ 1π' 18
    killed x = let i = pos (fst (invEq (fst (third-stem 10)) x)) in
      cong (fst enter) (sym (A.generates x)) ∙ homPresℤ· enter A.generator i
      ∙ cong (i ℤ[ π'Gr 17 Cν ]·_) dies ∙ rUnitℤ· (π'Gr 17 Cν) i

abstract
  eighteen : isContr (π' 18 Cν)
  eighteen = 1π' 18 , λ x → T.rec (ST.squash₂ _ _) (λ { (v , t) → sym (killed v) ∙ t })
    (post-surjective 17 inc connected x)

  upper : (f : S₊∙ 18 →∙ Cν) (x : π' 28 (S₊∙ 18)) → isInKer (π'∘∙Hom 27 f) x
  upper f = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
    cong (ST.map (_∘∙ g)) (isContr→isProp eighteen ST.∣ f ∣₂ (1π' 18))
      ∙ cong ST.∣_∣₂ (constantPointed≡ _ refl)

Clear : ℕ → Pointed₀ → Type₀
Clear d X = (f : X →∙ Cν) (x : π' 28 X) → isInKer (π'∘∙Hom 27 f) (pos d ℤ[ π'Gr 27 X ]· x)

abstract
  move : {d : ℕ} {X Y : Pointed₀} → typ X ≃ typ Y → isConnected 2 (typ Y) → Clear d Y → Clear d X
  move {d} {X} {Y} e c h = subst (λ Z → (z : Z) → Clear d (Z , z)) (sym (ua e))
    (λ z → Tr.rec (isPropΠ λ _ → isPropΠ λ _ → ST.squash₂ _ _) (λ p → subst (λ u → Clear d (typ Y , u)) p h)
      (fst (isConnectedPath 1 c (pt Y) z))) (pt X)

  natural : {X Y : Pointed₀} (i : X →∙ Y) (f : Y →∙ Cν) (x : π' 28 X) →
    fst (π'∘∙Hom 27 f) (fst (π'∘∙Hom 27 i) x) ≡ fst (π'∘∙Hom 27 (f ∘∙ i)) x
  natural i f = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂ (sym (∘∙-assoc f i u))

  previous : {X Y : Pointed₀} (i : X →∙ Y) (f : Y →∙ Cν)
    (lo : Clear 2 X) (v : π' 28 X) →
    fst (π'∘∙Hom 27 f) (pos 2 ℤ[ π'Gr 27 Y ]· fst (π'∘∙Hom 27 i) v) ≡ 1π' 28
  previous {X} i f lo v = cong (fst (π'∘∙Hom 27 f)) (sym (homPresℤ· (π'∘∙Hom 27 i) v (pos 2)))
    ∙ natural i f (pos 2 ℤ[ π'Gr 27 X ]· v) ∙ lo (f ∘∙ i) v

module Eighteen {X : Pointed₀} (c : isConnected 17 (typ X))
    (a : S₊∙ 17 →∙ X) (low : Exponent 2 (π'Gr 16 X)) where
  module Attach = CellExponent.At {X} 10 (fst a) (isConnectedSubtr 8 9 c)
  module B = Attach.Exact 27 16 13 refl c
    (inrConnected 14 (λ _ → tt) (fst a) (isConnected→isConnectedFun 14
      (isConnectedSubtr 14 4 (sphereConnected 17)))) (snd a)
  open Attach using (Y; q)
  open B using (top; G)
  private
    module V = GroupStr (snd G)
    W = π'Gr 27 (S₊∙ 18)
    module U = GroupStr (snd W)
    module Z = GroupStr (snd C)
    d = degree 16 2
    abstract
      normal : ST.∣ suspFun∙ (fst d) ∣₂ ≡ pos 2 ℤ[ π'Gr 17 (S₊∙ 18) ]· ST.∣ idfun∙ (S₊∙ 18) ∣₂
      normal = cong ST.∣_∣₂ (With.to-normal d)
        ∙ cong (fst E) (sym (pinchMultiple-class 16 2 (idfun∙ _)))
        ∙ homPresℤ· E ST.∣ idfun∙ (S₊∙ 17) ∣₂ (pos 2)
        ∙ cong (pos 2 ℤ[ π'Gr 17 (S₊∙ 18) ]·_)
          (cong ST.∣_∣₂ (sym (With.to-normal (idfun∙ (S₊∙ 17))) ∙ identity))
        where
        E : Cubical.Algebra.Group.Morphisms.GroupHom (π'Gr 16 (S₊∙ 17)) (π'Gr 17 (S₊∙ 18))
        E = suspMapπ'Hom {A = S₊∙ 17} 16
        identity : With.straight (idfun∙ (S₊∙ 17)) ≡ idfun∙ (S₊∙ 18)
        identity i .fst north = north
        identity i .fst south = south
        identity i .fst (merid z j) = merid z j
        identity i .snd = refl
    module Comparison (b : typ X) (p : (x : S₊ 17) → fst a (fst d x) ≡ b) where
      section : S₊∙ 18 →∙ Y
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

      s = π'∘∙Hom 27 section
      abstract
        scale : (x : fst W) → fst top (fst s x) ≡ pos 2 ℤ[ W ]· x
        scale x = agrees x ∙ MooreIncidence.Action.scale 16 26 (6 , refl)
          (suspFun∙ (fst d)) (pos 2 , refl , normal) x
          where
          agrees : (x : fst W) → fst top (fst s x) ≡ fst (π'∘∙Hom 27 (suspFun∙ (fst d))) x
          agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ v → cong ST.∣_∣₂
            (sym (∘∙-assoc q section v) ∙ cong (_∘∙ v) over)

        clear : Clear 2 X → Clear 4 Y
        clear lo f x = cong (fst h) (multiply G x 2 2)
          ∙ homPresℤ· h _ (pos 2) ∙ cong (pos 2 ℤ[ C ]·_) (sym same)
          ∙ sym (homPresℤ· h diff (pos 2))
          ∙ T.rec (ST.squash₂ _ _) (λ { (v , p) → cong (fst h)
            (cong (pos 2 ℤ[ G ]·_) (sym p)) ∙ previous B.i f lo v }) (B.kernel diff zero)
          where
          h : Cubical.Algebra.Group.Morphisms.GroupHom G C
          h = π'∘∙Hom 27 f
          v : fst G
          v = fst s (fst top x)
          diff : fst G
          diff = (pos 2 ℤ[ G ]· x) V.· V.inv v
          zero : isInKer top diff
          zero = pres· (snd top) _ _ ∙ cong₂ U._·_ (homPresℤ· top x (pos 2) ∙ sym (scale _))
            (presinv (snd top) v) ∙ U.·InvR _
          same : fst h diff ≡ fst h (pos 2 ℤ[ G ]· x)
          same = pres· (snd h) _ _ ∙ cong (fst h (pos 2 ℤ[ G ]· x) Z.·_)
            (presinv (snd h) v ∙ cong Z.inv (natural section f _ ∙ upper (f ∘∙ section) _) ∙ GroupTheory.inv1g C) ∙ Z.·IdR _

  abstract
    clear : Clear 2 X → Clear 4 Y
    clear lo f x = T.rec (ST.squash₂ _ _)
      (λ { (b , t) → Comparison.clear b (funExt⁻ t) lo f x })
      (free (a ∘∙ d) (source-degree 16 2 a ∙ low ST.∣ a ∣₂))
