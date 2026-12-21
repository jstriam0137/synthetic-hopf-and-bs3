{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module QuaternionicReadout where

-- A pointed map realizing the quaternionic projection in every degree.
-- This form of the projection acts directly on Toda defining systems.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Equiv using (_≃_; retEq; secEq; invEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Int using (ℤ; pos; abs; abs→⊎)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π'; -Π)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□; botᵣIso)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·-negsuc)
open import HopfKernel.WhiteheadSquare using (module Four)
open import SevenFibreHopf using (module Adj)
open import StemSeven.FourthStem using (q; chart)
open import FiveCoextensionSquare using (module W)
open import UnstableClient using (quaternionic)
open import QuaternionicAxes using (module Split)
import StemSeven.JamesSuspension as J
import SphereWeight
import Cubical.Algebra.Group.Instances.Int
open IsGroupHom

X = Ω (S₊∙ 4)
Y = Ω (S₊∙ 7)
σ = toSuspPointed (S₊∙ 3)

private
  e : (S₊ 3 × typ Y) ≃ typ X
  e = Split.map , Split.equiv

  abstract
    right : (y : typ Y) → snd (invEq e (fst (Ω→ q) y)) ≡ y
    right y = cong (λ z → snd (invEq e z)) (rUnit _ ∙ cong (fst (Ω→ q) y ∙_) (sym (snd σ)))
      ∙ cong snd (retEq e (pt (S₊∙ 3) , y))

    left : (x : S₊ 3) → snd (invEq e (fst σ x)) ≡ refl
    left x = cong (λ z → snd (invEq e z)) (lUnit _ ∙ cong (_∙ fst σ x) (sym (snd (Ω→ q))))
      ∙ cong snd (retEq e (x , refl))

project : X →∙ Y
fst project x = snd (invEq e x)
snd project = cong (fst project) (sym (snd σ)) ∙ left (pt (S₊∙ 3))

module At (n : ℕ) where
  module A = Adj (S₊∙ 3) n
  module B = Adj (S₊∙ 6) n
  top = compGroupHom A.down (compGroupHom (π'∘∙Hom n project) B.up)
  E = suspMapπ'Hom {A = S₊∙ 3} n
  post = π'∘∙Hom (suc n) q

  private
    module V = GroupStr (snd (π'Gr (suc n) (S₊∙ 7)))
    abstract
      first : (x : π' (suc (suc n)) (S₊∙ 7)) → fst top (fst post x) ≡ x
      first = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong (fst B.up) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ y →
          cong (fst project) (Ω→∘ q u (fst (toSuspPointed (S₊∙ (suc n))) y))
          ∙ right (fst (Iso.inv (botᵣIso {A = S₊∙ 6} (suc n)) u) y)))) ∙ cong ∣_∣₂ (Iso.sec (botᵣIso {A = S₊∙ 6} (suc n)) u)

      second : (x : π' (suc n) (S₊∙ 3)) → isInKer top (fst E x)
      second = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong (fst B.up) (cong (fst (π'∘∙Hom n project))
          (cong (fst A.down) (cong ∣_∣₂ (bot□ n u)) ∙ Iso.ret (fst A.adj) ∣ σ ∘∙ u ∣₂)
          ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ y → left (fst u y))))
        ∙ pres1 (snd B.up)

  abstract
    formula : (x : π' (suc (suc n)) (S₊∙ 4)) → fst top x ≡ fst (invEq (fst (quaternionic n)) x)
    formula x = let d = fst (quaternionic n) ; u , v = invEq d x in
      cong (fst top) (sym (secEq d x)) ∙ pres· (snd top) (fst post u) (fst E v)
      ∙ cong₂ V._·_ (first u) (second v) ∙ V.·IdR _

private
  H = GroupHom-HopfInvariant-π' 2
  module L = At 5
  G = π'Gr 6 (S₊∙ 7)
  module G = GroupStr (snd G)
  id₇ = ∣ idfun∙ (S₊∙ 7) ∣₂
  d = pos 2 ℤ[ G ]· id₇
  f = compGroupHom L.post H
  B = fst (quaternionic 5)
  a = fst (invEq B W.square)
  b = snd (invEq B W.square)

  abstract
    orientation : (fst L.top W.square ≡ d) ⊎ (fst L.top W.square ≡ G.inv d)
    orientation = let k , p = πₙ'Sⁿ-gen-by-idfun 6 a in
      Sum.rec (λ r → inl (L.formula _ ∙ p ∙ cong (_ℤ[ G ]· id₇) r))
        (λ r → inr (L.formula _ ∙ p ∙ cong (_ℤ[ G ]· id₇) r ∙ ℤ·-negsuc G 1 id₇))
        (abs→⊎ k 2 (SphereWeight.At.measure 6 f unit a k p ∙ cong abs align ∙ Four.whitehead-invariant))
      where
      unit : abs (fst f id₇) ≡ 1
      unit = cong (λ x → abs (fst H x)) (cong ∣_∣₂ (∘∙-idˡ q)) ∙ J.unit q chart
      align : fst f a ≡ fst H W.square
      align = sym (cong (fst H) (sym (secEq B W.square))
        ∙ pres· (snd H) (fst L.post a) (fst L.E b)
        ∙ cong (GroupStr._·_ (snd Cubical.Algebra.Group.Instances.Int.ℤGroup) (fst f a)) (J.first-invariant b)
        ∙ GroupStr.·IdR (snd Cubical.Algebra.Group.Instances.Int.ℤGroup) _)

  choose : Σ[ v ∈ (S₊∙ 7 →∙ S₊∙ 4) ]
    (((∣ v ∣₂ ≡ W.square) ⊎ (∣ v ∣₂ ≡ ∣ -Π W.w ∣₂)) × (fst L.top ∣ v ∣₂ ≡ d))
  choose = Sum.rec (λ p → W.w , inl refl , p) (λ p → -Π W.w , inr refl ,
    presinv (snd L.top) W.square ∙ cong G.inv p ∙ GroupTheory.invInv G d) orientation

w = fst choose
sign = fst (snd choose)
degree = snd (snd choose)
