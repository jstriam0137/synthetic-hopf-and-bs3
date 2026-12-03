{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.ColoredJoinLayerSummands where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (rUnit; symDistr)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma using (_×_; ΣPathP; Σ-cong-equiv-snd)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sum.Base using (_⊎_) renaming (inl to real; inr to extra)
open import Cubical.HITs.Pushout.Base using (Pushout; inl; inr; push; cofib; cofib∙)
open import Cubical.HITs.Pushout.Properties using (pushoutIso)
open import Cubical.HITs.Wedge.Base using (_⋁_; ⋁↪; ⋁gen∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import HopfInvariantOne.Geometry.ColoredJoinCells using (plus)
import HopfInvariantOne.Geometry.ColoredJoinTotalAttachment as Total
import HopfInvariantOne.Geometry.IndexedWedgeMapping as Wedge

-- Distribute the cofiber of a family of arrows over its labels. The
-- equivalence from left to right is induced by the actual two cofiber glues.
module Split (T : Type₀) {K D : T → Type₀} (e : (t : T) → K t → D t) where
  input : Σ T K → Σ T D
  input (t , k) = t , e t k
  module E = Total.Excision (fst {B = K}) input
  cocone : E.T.Data (Σ[ t ∈ T ] cofib (e t))
  E.T.Data.old cocone t = t , inl tt
  E.T.Data.cell cocone (t , d) = t , inr d
  E.T.Data.square cocone (t , k) i = t , push k (~ i)

  flatten : Iso (Pushout fst input) (Σ[ t ∈ T ] cofib (e t))
  Iso.fun flatten = E.T.realize cocone
  Iso.inv flatten (t , inl tt) = inl t
  Iso.inv flatten (t , inr d) = inr (t , d)
  Iso.inv flatten (t , push k i) = push (t , k) i
  Iso.ret flatten (inl t) = refl
  Iso.ret flatten (inr d) = refl
  Iso.ret flatten (push k i) = refl
  Iso.sec flatten (t , inl tt) = refl
  Iso.sec flatten (t , inr d) = refl
  Iso.sec flatten (t , push k i) = refl

  split : cofib∙ input ≃∙ ⋁gen∙ T (λ t → cofib∙ (e t))
  split = E.equivalence cocone (isoToIsEquiv flatten)

  local : (t : T) → cofib∙ (e t) →∙ cofib∙ input
  local t .fst (inl tt) = inl tt
  local t .fst (inr d) = inr (t , d)
  local t .fst (push k i) = push (t , k) i
  local t .snd = refl

  module W = Wedge.Family T (λ t → cofib∙ (e t))
  cell-square : (t : T) (z : cofib (e t)) → split .fst .fst (local t .fst z) ≡ inr (t , z)
  cell-square t (inl tt) = push t
  cell-square t (inr d) = refl
  cell-square t (push k i) j = compPath-filler' (push t) (λ a → inr (t , push k a)) (~ j) i

  on-cell : (t : T) → ≃∙map split ∘∙ local t ≡ W.enter t
  on-cell t = ΣPathP (refl , sym (rUnit refl)) ∙ ΣPathP (funExt (cell-square t) , λ i j → push t (i ∧ ~ j))

module Parameter (A : Type₀) (Q : Pointed₀) where
  S = plus A
  W = ⋁gen∙ A (λ _ → Q)
  private
    wing : Iso (S ⋁ Q) (A ⊎ typ Q)
    Iso.fun wing (inl (real a)) = real a
    Iso.fun wing (inl (extra tt)) = extra (pt Q)
    Iso.fun wing (inr b) = extra b
    Iso.fun wing (push tt i) = extra (pt Q)
    Iso.inv wing (real a) = inl (real a)
    Iso.inv wing (extra b) = inr b
    Iso.sec wing (real a) = refl
    Iso.sec wing (extra b) = refl
    Iso.ret wing (inl (real a)) = refl
    Iso.ret wing (inl (extra tt)) i = push tt (~ i)
    Iso.ret wing (inr b) = refl
    Iso.ret wing (push tt j) i = push tt (j ∨ ~ i)

    legs : A ⊎ typ Q → typ S × typ Q
    legs (real a) = real a , pt Q
    legs (extra b) = extra tt , b
    agrees : (x : S ⋁ Q) → ⋁↪ x ≡ legs (Iso.fun wing x)
    agrees (inl (real a)) = refl
    agrees (inl (extra tt)) = refl
    agrees (inr b) = refl
    agrees (push tt i) = refl

    normalize : Iso (typ (S ⋀∙ Q)) (cofib legs)
    normalize = pushoutIso (λ (_ : S ⋁ Q) → tt) ⋁↪ (λ _ → tt) legs
      (isoToEquiv wing) (idEquiv Unit) (idEquiv _) refl (funExt agrees)

    reduced : Iso (cofib legs) (typ W)
    Iso.fun reduced (inl tt) = inl tt
    Iso.fun reduced (inr (real a , b)) = inr (a , b)
    Iso.fun reduced (inr (extra tt , b)) = inl tt
    Iso.fun reduced (push (real a) i) = push a i
    Iso.fun reduced (push (extra b) i) = inl tt
    Iso.inv reduced (inl tt) = inl tt
    Iso.inv reduced (inr (a , b)) = inr (real a , b)
    Iso.inv reduced (push a i) = push (real a) i
    Iso.sec reduced (inl tt) = refl
    Iso.sec reduced (inr x) = refl
    Iso.sec reduced (push a i) = refl
    Iso.ret reduced (inl tt) = refl
    Iso.ret reduced (inr (real a , b)) = refl
    Iso.ret reduced (inr (extra tt , b)) = push (extra b)
    Iso.ret reduced (push (real a) i) = refl
    Iso.ret reduced (push (extra b) i) j = push (extra b) (i ∧ j)

  to-wedge : S ⋀∙ Q ≃∙ W
  to-wedge = isoToEquiv (compIso normalize reduced) , refl

  on-product : (a : A) (b : typ Q) → to-wedge .fst .fst (inr (real a , b)) ≡ inr (a , b)
  on-product a b = refl

module Disk (P : Type₀) {K D : Type₀} (e : K → D) where
  enter : P × K → P × D
  enter (p , k) = p , e k
  chart : cofib∙ enter ≃∙ (plus P ⋀∙ cofib∙ e)
  chart = compEquiv∙ (Split.split P (λ _ → e)) (invEquiv∙ (Parameter.to-wedge P (cofib∙ e)))

module Wedges (T : Type₀) {P Q : T → Pointed₀} (transform : (t : T) → P t ≃∙ Q t) where
  private
    v : (Σ T (λ t → typ (P t))) ≃ (Σ T (λ t → typ (Q t)))
    v = Σ-cong-equiv-snd (λ t → transform t .fst)
    convert = pushoutIso (λ (_ : T) → tt) (λ t → t , pt (P t)) (λ _ → tt) (λ t → t , pt (Q t))
      (idEquiv T) (idEquiv Unit) v refl (funExt λ t i → t , transform t .snd i)
  chart : ⋁gen∙ T P ≃∙ ⋁gen∙ T Q
  chart = isoToEquiv convert , refl

  module W = Wedge.Family T P
  module V = Wedge.Family T Q

  on-cell : (t : T) → ≃∙map chart ∘∙ W.enter t ≡ V.enter t ∘∙ ≃∙map (transform t)
  on-cell t = ΣPathP (refl ,
    sym (rUnit (sym (push t ∙ sym letter))) ∙ symDistr (push t) (sym letter))
    where
    letter : inr (t , transform t .fst .fst (pt (P t))) ≡ inr (t , pt (Q t))
    letter i = inr (t , transform t .snd i)

module Layers (T : Type₀) (P : T → Type₀) {K D : Type₀} (e : K → D) where
  enter : (Σ[ t ∈ T ] P t × K) → (Σ[ t ∈ T ] P t × D)
  enter (t , p , k) = t , p , e k
  chart : cofib∙ enter ≃∙ ⋁gen∙ T (λ t → plus (P t) ⋀∙ cofib∙ e)
  chart = compEquiv∙ (Split.split T (λ t → Disk.enter (P t) e))
    (Wedges.chart T (λ t → Disk.chart (P t) e))

  module Row = Split T (λ t → Disk.enter (P t) e)
  module Charts = Wedges T (λ t → Disk.chart (P t) e)
  abstract
    on-cell : (t : T) → ≃∙map chart ∘∙ Row.local t ≡ Charts.V.enter t ∘∙ ≃∙map (Disk.chart (P t) e)
    on-cell t = ∘∙-assoc (≃∙map Charts.chart) (≃∙map Row.split) (Row.local t)
      ∙ cong (≃∙map Charts.chart ∘∙_) (Row.on-cell t) ∙ Charts.on-cell t
