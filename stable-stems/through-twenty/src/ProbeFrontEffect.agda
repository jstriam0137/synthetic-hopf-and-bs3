{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeFrontEffect where

-- A comparison chosen using the marked quaternionic and octonionic
-- axes is unique on the smaller test up to a loop defined on U⁺.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (assoc; cong-∙)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as T
open import StableTower using (T₁₂)
open import ProbeFrontMotion using (act; w₀; u)
open import ProbeMatchRule using (Move)
open import ProbeProjectiveRestriction using (W′)
open import PointwiseProbeNull using (module P)
import ProbeFrontPath
import ProbeFrontMotion

private
  abstract
    combine : {X Y : Type} {x y : X} {z : Y} (f : X → Y) (r : x ≡ x)
      (p q : x ≡ y) (a b : f y ≡ z) → r ∙ q ≡ p → a ≡ b →
      cong f r ∙ (cong f q ∙ b) ≡ cong f p ∙ a
    combine f r p q a b h k = assoc _ _ _
      ∙ cong₂ _∙_ (sym (cong-∙ f r q) ∙ cong (cong f) h) (sym k)

module Over (t : T₁₂) where
  module A = ProbeFrontPath.Over t using (Match; Chosen; Data; exists; obtain; module M;
    module F; Comparison; key; k; path; suffix; fixed)
  open A using (Match; Chosen; Data; Comparison; key; k)
  Source = Σ[ p ∈ Match ] Chosen p × Data
  compare : Source → Comparison
  compare (p , _ , d) = A.path p d
  change : Move → (x : typ P.U⁺) → fst k x ≡ fst k x
  change m x = cong (fst key) (act m x)
  Effect : Source → Source → Move → Type
  Effect a b m = (w : typ W′) → change m (u w) ∙ compare b (w₀ w) ≡ compare a (w₀ w)
  abstract
    possible : T.∥ Source ∥₁
    possible = T.map2 (λ { (p , a) d → p , a , d }) A.obtain A.exists

    moves : (a b : Source) → T.∥ Σ[ m ∈ Move ] Effect a b m ∥₁
    moves (p , h , a) (q , j , b) = T.map2
      (λ { (m , e) r → m , λ w → combine (fst key) (act m (u w))
        (A.F.route p (w₀ w)) (A.F.route q (w₀ w)) (A.suffix a (w₀ w)) (A.suffix b (w₀ w))
        (e w) (λ i → r i (w₀ w)) })
      (ProbeFrontMotion.At.Pair.obtain A.M.N.line p q (A.M.same p q h j))
      (A.fixed a b)
