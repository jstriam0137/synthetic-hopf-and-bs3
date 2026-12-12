{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module StemSeven.JamesLiftable where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.HITs.Sn
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.HITs.Wedge.Base using (_⋁_; ⋁↪; fold⋁)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.James.Inductive.Base as W
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfKernel.AttachmentKernel using (post-injective)
import StemSeven.JamesReading as J
import StemSeven.JamesFinite as Fin
import StemSeven.JamesFiniteNull as N
import StemSeven.JamesBoundary as B

import OrderedJamesPairs as Pairs
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

private
  X = S₊∙ 4
  Y = S₊∙ 9
  Z = Ω Y
  σ = toSuspPointed (S₊∙ 8)
  s = fst σ
  e = J.J₂.C≃J₂
  j = J.J₂.Stage.𝕁₂≃P[X×X←X⋁X→X]

  one : typ X → J.J₂.Stage.𝕁 1
  one x = x W.∷ W.[]
  two : typ X → typ X → J.J₂.Stage.𝕁 2
  two x y = x W.∷ one y

  target : J.J₂.Stage.𝕁 2 → typ Z
  target w = s (fst J.collapse (invEq e w))

  one-null : (x : typ X) → target (W.incl (one x)) ≡ refl
  one-null x = cong (s ∘ fst J.collapse)
    (cong (invEq e) (sym (at x)) ∙ retEq e (P.inr x)) ∙ snd σ
    where
    at : (x : typ X) → fst e (P.inr x) ≡ W.incl (one x)
    at x = cong (invEq j ∘ fst J.J₂.M≃J₂push) (retEq J.J₂.M≃C (P.inr x))
      ∙ retEq j (W.incl (one x))

  pair : typ X → typ X → typ Z
  pair = λ x y → target (two x y)
  right-base : (x : typ X) → pair x (pt X) ≡ refl
  right-base x = cong target (cong (x W.∷_) (sym (W.unit W.[]))
    ∙ sym (W.incl∷ x W.[])) ∙ one-null x
  left-base : (y : typ X) → pair (pt X) y ≡ refl
  left-base y = cong target (sym (W.unit (one y))) ∙ one-null y

  module H = Pairs.Pairs X Y pair right-base left-base
  pairs₂ : J.J₂.Stage.𝕁 2 → typ Z
  pairs₂ w = H.all-pairs (Pairs.flatten w)

-- On a length-three word the detector retains the ordered subwords of
-- length two. The resulting loop extends the suspended stage collapse.
pairs-three : typ Fin.three → typ Z
pairs-three w = H.all-pairs (Pairs.flatten w)

private
  V = P.Pushout (⋁↪ {A = X} {B = X}) fold⋁
  l r : V → typ Z
  l = pairs₂ ∘ invEq j
  r = target ∘ invEq j
  on-product : (p : typ X × typ X) → l (P.inl p) ≡ r (P.inl p)
  on-product (x , y) = cong pairs₂ (retEq j (two x y))
    ∙ H.two-law x y ∙ cong target (sym (retEq j (two x y)))
  on-sphere : (x : typ X) → l (P.inr x) ≡ r (P.inr x)
  on-sphere x = cong pairs₂ (retEq j (W.incl (one x)))
    ∙ H.one-law x ∙ sym (one-null x) ∙ cong target (sym (retEq j (W.incl (one x))))

  squares : (w : X ⋁ X) → Type₀
  squares w = PathP (λ i → l (P.push w i) ≡ r (P.push w i))
    (on-product (⋁↪ w)) (on-sphere (fold⋁ w))
  connected-squares : (w : X ⋁ X) → isConnected 5 (squares w)
  connected-squares w = isConnectedPathP 5
    (isConnectedPath 6 (isConnectedPath 7 (isConnectedSubtr 8 2 (sphereConnected 9)) _ _) _ _) _ _

  assemble : ((w : X ⋁ X) → squares w) → (z : V) → l z ≡ r z
  assemble h (P.inl p) = on-product p
  assemble h (P.inr x) = on-sphere x
  assemble h (P.push w i) = h w i

  compare : PT.∥ ((w : J.J₂.Stage.𝕁 2) → pairs₂ w ≡ target w) ∥₁
  compare = PT.map (λ h w → cong pairs₂ (sym (retEq j w)) ∙ assemble h (fst j w)
    ∙ cong target (retEq j w)) (Dim.pushout 3 _ _
      (Dim.weaken (Dim.weaken (Dim.weaken Dim.unit))) (Dim.sphere 4) (Dim.sphere 4) squares connected-squares)

extension : PT.∥ Σ[ h ∈ (Fin.three →∙ Z) ] (h ∘∙ N.include ≡ σ ∘∙ J.collapse) ∥₁
extension = PT.map point compare
  where
  point : ((w : J.J₂.Stage.𝕁 2) → pairs₂ w ≡ target w)
    → Σ[ h ∈ (Fin.three →∙ Z) ] (h ∘∙ N.include ≡ σ ∘∙ J.collapse)
  point agree = (pairs-three , via (pt J.stage) ∙ snd σ) ,
    →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt via)
    where
    via : (c : typ J.stage) → pairs-three (fst N.include c) ≡ s (fst J.collapse c)
    via c = agree (fst e c) ∙ cong (s ∘ fst J.collapse) (retEq e c)

private
  inc = π'∘∙Hom 10 N.include
  readH = π'∘∙Hom 10 J.read-word
  q = π'∘∙Hom 10 J.collapse
  postσ = π'∘∙Hom 10 σ
  read₃ = π'∘∙Hom 10 Fin.read-three

  composition : {A B C : Pointed₀} (g : B →∙ C) (f : A →∙ B) (x : π' 11 A)
    → fst (π'∘∙Hom 10 g) (fst (π'∘∙Hom 10 f) x) ≡ fst (π'∘∙Hom 10 (g ∘∙ f)) x
  composition g f = ST.elim (λ _ → ST.isSetPathImplicit)
    λ h → cong ST.∣_∣₂ (sym (∘∙-assoc g f h))

finite-zero→collapse-zero : (x : π' 11 J.stage) → fst inc x ≡ 1π' 11 → fst q x ≡ 1π' 11
finite-zero→collapse-zero x null = PT.rec (ST.squash₂ _ _) (λ { (h , agree) →
  post-injective 10 σ (isConnectedFunSubtr 13 3 _ (isConnectedσ 7 {A = S₊∙ 8} (sphereConnected 8)))
    (fst q x) (composition σ J.collapse x ∙ cong (λ f → fst (π'∘∙Hom 10 f) x) (sym agree)
      ∙ sym (composition h N.include x) ∙ cong (fst (π'∘∙Hom 10 h)) null
      ∙ IsGroupHom.pres1 (snd (π'∘∙Hom 10 h))) }) extension

read-zero→collapse-zero : (x : π' 11 J.stage) → fst readH x ≡ 1π' 11 → fst q x ≡ 1π' 11
read-zero→collapse-zero x null = finite-zero→collapse-zero x
  (post-injective 10 Fin.read-three (isConnectedFunSubtr 13 3 _ Fin.read-three-connected)
    (fst inc x) (composition Fin.read-three N.include x
      ∙ cong (λ f → fst (π'∘∙Hom 10 f) x) N.read-agrees ∙ null))

-- The explicit three-disk boundary has an undoubled lift.
third-collapse-zero : fst q ST.∣ B.third-attaching ∣₂ ≡ 1π' 11
third-collapse-zero = finite-zero→collapse-zero ST.∣ B.third-attaching ∣₂ N.attaching-in-third-null

third-lift : PT.∥ Σ[ k ∈ π' 11 J.Q.fib ]
  (fst (J.Q.fib→A 10) k ≡ ST.∣ B.third-attaching ∣₂) ∥₁
third-lift = J.Q.Ker-A→B⊂Im-fib→A 10 ST.∣ B.third-attaching ∣₂ third-collapse-zero

