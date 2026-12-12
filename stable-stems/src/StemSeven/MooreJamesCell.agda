{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.MooreJamesCell where

-- Use the actual two-letter James pushout to lift its attaching
-- sphere into the circle bundle. One point in the circle over the
-- cone vertex gives one lift of the 4-cell, leaving out its 5-cell.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Path using (compPathrEquiv)
open import Cubical.Data.Sigma using (Σ-cong-equiv-snd; Σ-cong-equiv-fst; ΣPathP)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join)
open import Cubical.HITs.Wedge using (fold⋁)
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import HopfKernel.JamesStage using (module Cell)
open import TorusSmallRestriction using (BT)
open import StemSeven.ProjectiveExtension using (module CP; L; line; total)
open import StemSeven.ProjectiveApproximation using (classifying; on-unit)

module J₂ = Cell (S₊∙ 1)
module Read = J₂.LoopComparison 2 (sphereConnected 2) (isConnectedSubtr 2 1 (sphereConnected 2))

b : L → typ BT
b = classifying
R = Σ[ x ∈ L ] pt BT ≡ b x

private
  d : J₂.C → typ BT
  d = b ∘ Read.cell→Ω
  fibre : J₂.C → Type₀
  fibre y = pt BT ≡ d y

R₁ = Σ[ x ∈ S₊ 2 ] fibre (P.inr x)
R₂ = Σ J₂.C fibre

private
  base : (x : S₊ 2) → d (P.inr x) ≡ CP.classifier 1 (invEq line x)
  base x = cong b (Read.bottom-is-suspension-unit x) ∙ on-unit x

chart : R₁ ≃ S₊ 3
chart = compEquiv (Σ-cong-equiv-snd (λ x → compPathrEquiv (base x)))
  (compEquiv (Σ-cong-equiv-fst {B = CP.principal 1} (invEquiv line)) (total 1))

private
  v : J₂.C
  v = P.inl tt
  w : S₊ 3 → S₊ 2
  w z = fold⋁ (J₂.W (sphere→Join 1 1 z))
  edge : (z : S₊ 3) → v ≡ P.inr (w z)
  edge z = P.push (sphere→Join 1 1 z)

  at-pole : d (P.inr (ptSn 2)) ≡ pt BT
  at-pole = base (ptSn 2) ∙ cong (CP.classifier 1) (retEq line (pt (CP.HP∙ 1)))
  p : fibre v
  p = sym (cong d (edge (ptSn 3)) ∙ at-pole)

  liftEdge : (z : S₊ 3) → singlP (λ i → fibre (edge z i)) p
  liftEdge z = fst (isContrSinglP (λ i → fibre (edge z i)) p)
  rim : S₊ 3 → R₁
  rim z = w z , fst (liftEdge z)
  enter : R₁ → R₂
  enter (x , r) = P.inr x , r

attaching : S₊ 3 → S₊ 3
attaching = fst chart ∘ rim
four = P.cofib attaching

cell : four → R₂
cell (P.inl tt) = v , p
cell (P.inr z) = enter (invEq chart z)
cell (P.push z i) = (ΣPathP (edge z , snd (liftEdge z))
  ∙ cong enter (sym (retEq chart (rim z)))) i

read : R₂ → R
read (x , r) = Read.cell→Ω x , r

include : four → R
include = read ∘ cell

quotient = P.cofib include
