{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.AtomicEndpointScores where

-- Transfer the endpoint obstruction to the exact finite count vectors
-- used by the actual May matrix. All cut targets in all source columns
-- fail every saturation test defined by a zero/one vertex coloring.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
import HopfInvariantOne.Algebra.MayAtomicTensorWords as T
import HopfInvariantOne.Algebra.MayAtomicWordDegrees as S
import HopfInvariantOne.Algebra.RectangularAtomicGrading as Numeric
import HopfInvariantOne.Algebra.ExteriorTensorBasis as Counts
import HopfInvariantOne.Algebra.ExteriorBarPrimitiveCochains as Atom
import HopfInvariantOne.Algebra.ExteriorWordCounts as Count
import HopfInvariantOne.Algebra.EdgeEndpointCharges as Charge
import HopfInvariantOne.Algebra.BinaryEdgeEndpoints as Edge
import HopfInvariantOne.Algebra.AtomicCutFamilies as Targets
import HopfInvariantOne.Algebra.AtomicEdgeGradings as G
import HopfInvariantOne.Algebra.CheckedWordSums as Sum

each-checked : {I J : Type₀} (P Q : I → Type₀) (assign : (z : I) → P z → J)
  (R : J → Type₀) → ((z : I) (p : P z) → Q z → R (assign z p)) → {xs : List I}
  → (ps : G.Each P xs) → G.Each Q xs → G.Each R (Sum.Checked.list P assign ps)
each-checked P Q assign R good G.nil G.nil = G.nil
each-checked P Q assign R good (G.cons {a} p ps) (G.cons q qs) = G.cons (good a p q) (each-checked P Q assign R good ps qs)

module Construction (d : ℕ) (f : ℕ → ℕ) (bit : (i : ℕ) → f i ≤ 1) where
  private
    r = d · d
    module C = T.Rectangle d d
    module F = Charge.Potential f
    module N = Targets.InDegree d
  ends starts : Counts.Index r → ℕ
  ends = Numeric.sumCounts r (λ i → f (Edge.end (C.coordinates i)))
  starts = Numeric.sumCounts r (λ i → f (Edge.start (C.coordinates i)))
  count = Count.Construction.count r
  ends-word : (n : ℕ) (w : Atom.Construction.Word r n) → ends (count n w) ≡ F.ends n (C.expand n w)
  ends-word n w = Numeric.counts-word r n (λ i → f (Edge.end (C.coordinates i))) w
    ∙ S.At.cost-expand d n (λ a → f (Edge.end a)) w
  starts-word : (n : ℕ) (w : Atom.Construction.Word r n) → starts (count n w) ≡ F.starts n (C.expand n w)
  starts-word n w = Numeric.counts-word r n (λ i → f (Edge.start (C.coordinates i))) w
    ∙ S.At.cost-expand d n (λ a → f (Edge.start a)) w

  Saturated : (n : ℕ) → Counts.Index r → Type₀
  Saturated n a = (ends a ≡ n) × (starts a ≡ 0)
  decide : (n : ℕ) (a : Counts.Index r) → Dec (Saturated n a)
  decide n a with Nat.discreteℕ (ends a) n | Nat.discreteℕ (starts a) 0
  ... | no minus | _ = no (λ h → minus (h .fst))
  ... | yes eq | no minus = no (λ h → minus (h .snd))
  ... | yes eq | yes eq′ = yes (eq , eq′)

  saturated-word : (n : ℕ) (w : Atom.Construction.Word r n) → F.Saturated n (C.expand n w) → Saturated n (count n w)
  saturated-word n w sat = (ends-word n w ∙ sat .fst) , (starts-word n w ∙ sat .snd)

  all-cuts-miss : (k n : ℕ) (c : N.Checked (suc k) n)
    → G.Each (λ z → ¬ Saturated (suc n) (count (suc n) (z .fst))) (N.From.terms k n c)
  all-cuts-miss k n c = each-checked (G.Grade n x) (F.Balance n x m) (N.From.target k n c)
    (λ z → ¬ Saturated m (count m (z .fst))) excludes (G.cut-grades n x) (F.cuts n x)
    where
    m = suc n
    x = C.expand n (c .fst)
    excludes : (z : T.Word m) (grade : G.Grade n x z) → F.Balance n x m z → ¬ Saturated m (count m (N.From.atom-word k n c z grade))
    excludes z grade balanced sat = F.Bounded.separates bit n x z balanced
      ((sym (cong (F.ends m) exp) ∙ sym (ends-word m a) ∙ sat .fst) ,
       (sym (cong (F.starts m) exp) ∙ sym (starts-word m a) ∙ sat .snd))
      where a = N.From.atom-word k n c z grade; exp = N.From.expands k n c z grade
