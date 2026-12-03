{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.MilnorWordBlockSlots where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
import Cubical.Data.List as L
import Cubical.Data.Vec as V
import HopfInvariantOne.Algebra.ProjectiveMilnorWordVariables as Vars
import HopfInvariantOne.Algebra.ProjectiveMilnorWeightedPaths as W
import HopfInvariantOne.Algebra.WordVariableBlockSeparation as B
import HopfInvariantOne.Algebra.ProjectiveMilnorDyadicSequence as Seq

private
  convert : ∀ {p} {A B : Type₀} (f : A → B) (xs : V.Vec A p) → W.list (V.map f xs) ≡ L.map f (W.list xs)
  convert f V.[] = refl
  convert f (x V.∷ xs) = cong (f x L.∷_) (convert f xs)

positions : ∀ p → L.List (Vars.Grade p)
positions zero = L.[]
positions (suc p) = (1 V.∷ V.replicate 0) L.∷ L.map (0 V.∷_) (positions p)
positions-native : ∀ p → W.list (Vars.slots p) ≡ positions p
positions-native zero = refl
positions-native (suc p) = cong ((1 V.∷ V.replicate 0) L.∷_) (convert (0 V.∷_) (Vars.slots p) ∙ cong (L.map (0 V.∷_)) (positions-native p))

separate : ∀ p q → positions (p + q) ≡ L.map (B.At.left p q) (positions p) L.++ L.map (B.At.right p q) (positions q)
separate zero q = sym (L.map-id (positions q))
separate (suc p) q = cong₂ L._∷_ (cong (1 V.∷_) (sym (B.At.zeros p q p q))) tails
  where
  pad : ∀ {n} → Vars.Grade n → Vars.Grade (suc n)
  pad v = 0 V.∷ v
  tails : L.map (pad {p + q}) (positions (p + q)) ≡ L.map (B.At.left (suc p) q) (L.map (pad {p}) (positions p)) L.++ L.map (B.At.right (suc p) q) (positions q)
  tails = cong (L.map (pad {p + q})) (separate p q)
    ∙ sym (L.map++ (pad {p + q}) (L.map (B.At.left p q) (positions p)) (L.map (B.At.right p q) (positions q)))
    ∙ cong₂ L._++_ (L.map-∘ (pad {p + q}) (B.At.left p q) (positions p) ∙ sym (L.map-∘ (B.At.left (suc p) q) (pad {p}) (positions p)))
      (L.map-∘ (pad {p + q}) (B.At.right p q) (positions q))

clock : ∀ n → L.List (Vars.Grade n)
clock n = L.rev (positions n)
clock-split : ∀ p q → clock (p + q) ≡ L.map (B.At.right p q) (clock q) L.++ L.map (B.At.left p q) (clock p)
clock-split p q = cong L.rev (separate p q) ∙ L.rev-++ (L.map (B.At.left p q) (positions p)) (L.map (B.At.right p q) (positions q))
  ∙ cong₂ L._++_ (sym (L.rev-map-comm (B.At.right p q) (positions q))) (sym (L.rev-map-comm (B.At.left p q) (positions p)))

module Native (p : ℕ) where
  module D = Seq.At (Vars.R p) (Vars.two-zero p) (Vars.Grade p) Vars.monomial using (reverse)
  flip : ∀ xs → D.reverse xs ≡ L.rev xs
  flip L.[] = refl
  flip (x L.∷ xs) = cong (L._++ (x L.∷ L.[])) (flip xs)
  literal : D.reverse (W.list (Vars.slots p)) ≡ clock p
  literal = flip _ ∙ cong L.rev (positions-native p)
