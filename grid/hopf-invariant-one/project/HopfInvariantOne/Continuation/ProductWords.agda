{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductWords where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; isSetℕ)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.FinData.Base as F
open import Cubical.Data.Sigma using (Σ≡Prop)
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Words
import HopfInvariantOne.Geometry.ActualOperationFreeBar as Bar
import HopfInvariantOne.Geometry.FreeBarInteriorFacePrefix as Insert
import HopfInvariantOne.Geometry.GradedActualBarCup as X
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.NormalizedBarAxisTail as Head

data Tape : ℕ → Type₀ where
  nil : Tape 0
  cons : ∀ {n} (a : ℕ) (θ : BasisWord (suc a)) → Tape n → Tape (suc n)

profile : ∀ {n} → Tape n → F.Fin n → ℕ
profile (cons a θ w) F.zero = a
profile (cons a θ w) (F.suc s) = profile w s

weight : ∀ {n} → Tape n → ℕ
weight {n} w = Weight.sumFin n (λ k → suc (profile w k))

join : ∀ {p q} → Tape p → Tape q → Tape (p + q)
join nil v = v
join (cons a θ u) v = cons a θ (join u v)

addition : ∀ {p q} (u : Tape p) (v : Tape q) → weight (join u v) ≡ weight u + weight v
addition nil v = refl
addition (cons a θ u) v = cong (suc a +_) (addition u v) ∙ +-assoc (suc a) (weight u) (weight v)

module At (range : G.Cutoffs) where
  private
    module A = G.In range using (slots; module At)
    module Xr = X.In.At range using (I; axis)
  labels : ∀ {n} (w : Tape n) → Words.Labels (A.slots n (profile w))
  labels nil = tt
  labels (cons a θ w) = θ , labels w
  index : ∀ {n d} (w : Tape n) → weight w ≡ d → Xr.I n d
  index w eq = (profile w , eq) , labels w
  cell : ∀ {n d} (w : Tape n) → weight w ≡ d → Bar.In.B range d n .fst
  cell {n} {d} w eq = Xr.axis n d (index w eq)

  cast : ∀ {n d d'} (w : Tape n) (eq : weight w ≡ d) (p : d ≡ d')
    (eq' : weight w ≡ d') → subst (λ u → Bar.In.B range u n .fst) p (cell w eq) ≡ cell w eq'
  cast {n} {d} w eq = J (λ d' p → (eq' : weight w ≡ d')
    → subst (λ u → Bar.In.B range u n .fst) p (cell w eq) ≡ cell w eq') λ eq' →
    substRefl {B = λ u → Bar.In.B range u n .fst} {x = d} (cell w eq)
    ∙ cong (cell w) (isSetℕ _ _ eq eq')

  tail : ∀ {n d} a θ (w : Tape n) (eq : weight (cons a θ w) ≡ d)
    → Head.At.tail range n d (index (cons a θ w) eq) ≡ cell w refl
  tail a θ w eq = refl

  prefix : ∀ {n d} a θ (w : Tape n) (eq : weight w ≡ d)
    → Insert.At.Prefix.In.prefix range a θ n d .fst (cell w eq)
      ≡ cell (cons a θ w) (cong (suc a +_) eq)
  prefix {n} {d} a θ w eq = cong (Xr.axis (suc n) (suc a + d))
    (λ i → shift i , θ , labels w)
    where
    before = Insert.At.Prefix.In.profile range a θ n d (profile w , eq)
    after = index (cons a θ w) (cong (suc a +_) eq) .fst
    shift : before ≡ after
    shift = Σ≡Prop (λ _ → isSetℕ _ _) (funExt λ { F.zero → refl ; (F.suc s) → refl })
