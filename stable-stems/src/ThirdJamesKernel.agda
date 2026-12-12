{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module ThirdJamesKernel where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int using (ℤ; pos)
open import Cubical.HITs.Sn using (S₊∙; ptSn)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
import JamesRimPrimaryLift as J
import JamesRimFiniteStage as F
import ThirdJamesFiniteNull as Fin
import ThirdJamesCharacteristicCover as C

private
  K = C.LES.fib
  D = π'Gr 4 K
  G = π'Gr 4 J.stage
  axis = C.LES.fib→A 4
  step = C.LES.A→B 4
  read = π'∘∙Hom 4 J.read-word
  read₃ = π'∘∙Hom 4 F.read-three
  S = S₊∙ 5

  P = C.cover (ptSn 5) ≡ pt K
  pointed-class : P → π' 5 K
  pointed-class p = ST.∣ (C.cover , p) ∣₂

  p-exists : PT.∥ P ∥₁
  p-exists = Tr.rec PT.squash₁ PT.∣_∣₁ (fst (isConnectedPath 1
    (isConnectedSubtr 2 4 C.fibre-connected) _ _))
  p-agrees : (p q : P) → pointed-class p ≡ pointed-class q
  p-agrees p q = Tr.rec (ST.squash₂ _ _) (cong pointed-class)
    (fst (isConnectedPath 1 (isConnectedPath 2 (isConnectedSubtr 3 3 C.fibre-connected) _ _) p q))

fibre-generator : π' 5 K
fibre-generator = PT.rec→Set ST.squash₂ pointed-class p-agrees p-exists

private
  choose : (p : P) → pointed-class p ≡ fibre-generator
  choose p = cong (PT.rec→Set ST.squash₂ pointed-class p-agrees) (PT.squash₁ PT.∣ p ∣₁ p-exists)

  span : (x : π' 5 K) → PT.∥ Σ[ z ∈ ℤ ] (z ℤ[ D ]· fibre-generator ≡ x) ∥₁
  span x = PT.rec PT.squash₁ with-point p-exists
    where
    basis = degree-basis 4
    bh = GroupEquiv→GroupHom basis
    with-point : P → PT.∥ Σ[ z ∈ ℤ ] (z ℤ[ D ]· fibre-generator ≡ x) ∥₁
    with-point p = PT.map (λ { (a , eq) → let
        z = invEq (fst basis) a
        h = π'∘∙Hom 4 (C.cover , p)
        at-one = cong (fst h) (degree-basis-at-one 4) ∙ cong ST.∣_∣₂ (∘∙-idˡ (C.cover , p)) ∙ choose p
      in z , (cong (z ℤ[ D ]·_) (sym at-one)
        ∙ sym (homPresℤ· h (fst bh (pos 1)) z)
        ∙ cong (fst h) (sym (homPresℤ· bh (pos 1) z) ∙
          cong (fst bh) (rUnitℤ·ℤ z) ∙ secEq (fst basis) a) ∙ eq) })
      (post-surjective 4 (C.cover , p) C.cover-connected x)

  compose : (u : π' 5 J.stage) → fst read₃ (fst step u) ≡ fst read u
  compose = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
    (sym (∘∙-assoc F.read-three Fin.include f) ∙ cong (_∘∙ f) Fin.read-agrees)

generator : π' 5 J.stage
generator = fst axis fibre-generator

read-generator-zero : fst read generator ≡ 1π' 5
read-generator-zero = sym (compose generator) ∙ cong (fst read₃)
  (C.LES.Im-fib→A⊂Ker-A→B 4 generator PT.∣ fibre-generator , refl ∣₁)
  ∙ IsGroupHom.pres1 (snd read₃)

read-zero→multiple : (x : π' 5 J.stage) → fst read x ≡ 1π' 5 →
  PT.∥ Σ[ z ∈ ℤ ] (z ℤ[ G ]· generator ≡ x) ∥₁
read-zero→multiple x zero = PT.rec PT.squash₁
  (λ { (u , q) → PT.map (λ { (z , p) → z , sym (homPresℤ· axis fibre-generator z)
    ∙ cong (fst axis) p ∙ q }) (span u) })
  (C.LES.Ker-A→B⊂Im-fib→A 4 x (post-injective 4 F.read-three
    (isConnectedFunSubtr 7 1 _ F.read-three-connected) (fst step x) (compose x ∙ zero)))

multiple→read-zero : (x : π' 5 J.stage) →
  PT.∥ Σ[ z ∈ ℤ ] (z ℤ[ G ]· generator ≡ x) ∥₁ → fst read x ≡ 1π' 5
multiple→read-zero x = PT.rec (ST.squash₂ _ _) (λ { (z , eq) →
  sym (compose x) ∙ cong (fst read₃) (C.LES.Im-fib→A⊂Ker-A→B 4 x
    PT.∣ (z ℤ[ D ]· fibre-generator) , homPresℤ· axis fibre-generator z ∙ eq ∣₁)
    ∙ IsGroupHom.pres1 (snd read₃) })
