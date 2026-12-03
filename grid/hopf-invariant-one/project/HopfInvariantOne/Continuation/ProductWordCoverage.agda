{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ProductWordCoverage where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; isSetℕ)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (Σ-syntax)
import Cubical.Data.FinData.Base as F
open import HopfInvariantOne.Algebra.AdemRewriting using (BasisWord)
import HopfInvariantOne.Algebra.MayTensorWeight as Weight
import HopfInvariantOne.Algebra.MilnorConcatenation as Cat
import HopfInvariantOne.Geometry.ActualBarWordSeparation as Words
import HopfInvariantOne.Geometry.ActualOperationWordBoundary as Ops
import HopfInvariantOne.Geometry.GlobalOperationWordPolynomial as Polynomial
import HopfInvariantOne.Geometry.GradedActualBarCup as X
import HopfInvariantOne.Geometry.GradedStableMilnorBarCochains as G
import HopfInvariantOne.Geometry.OperationWordProductSplit as Ordered
import HopfInvariantOne.Geometry.OrderedWordTensorEvaluation as E
open import HopfInvariantOne.Continuation.ProductWords as T
  using (Tape; nil; cons; profile; weight; join)

split : (p q : ℕ) (w : Tape (p + q)) → Σ[ u ∈ Tape p ] Σ[ v ∈ Tape q ] join u v ≡ w
split zero q w = nil , w , refl
split (suc p) q (cons a θ w) = cons a θ u , v , cong (cons a θ) eq
  where
  u = split p q w .fst
  v = split p q w .snd .fst
  eq = split p q w .snd .snd

operations : ∀ {n} (w : Tape n) → Ops.Tuple n (profile w)
operations (cons a θ w) F.zero = θ .fst , θ .snd .snd
operations (cons a θ w) (F.suc i) = operations w i

word : ∀ {n} → Tape n → E.Tape n
word w = Polynomial.letters (operations w)

prefix-tape : ∀ {p q} (u : Tape p) (v : Tape q) → Ordered.prefix p q (word (join u v)) ≡ word u
prefix-tape nil v = funExt λ ()
prefix-tape (cons a θ u) v = funExt λ { F.zero → refl ; (F.suc i) → funExt⁻ (prefix-tape u v) i }

suffix-tape : ∀ {p q} (u : Tape p) (v : Tape q) → Ordered.suffix p q (word (join u v)) ≡ word v
suffix-tape nil v = refl
suffix-tape (cons a θ u) v = suffix-tape u v

module At (range : G.Cutoffs) where
  private
    module W = T.At range
    module Xr = X.In.At range using (I; tape)
    Raw : ℕ → Type₀
    Raw n = Σ[ p ∈ (F.Fin n → ℕ) ] Words.Labels (G.In.slots range n p)
    view : ∀ {n} → Tape n → Raw n
    view w = profile w , W.labels w
    push : ∀ {n} → ℕ → (F.Fin n → ℕ) → F.Fin (suc n) → ℕ
    push a p F.zero = a
    push a p (F.suc i) = p i
    front : ∀ {n} (a : ℕ) (θ : BasisWord (suc a)) → Raw n → Raw (suc n)
    front a θ (p , z) = push a p , θ , z
    decode : ∀ n → Raw n → Tape n
    decode zero r = nil
    decode (suc n) (p , θ , z) = cons (p F.zero) θ (decode n ((λ i → p (F.suc i)) , z))
    view-cons : ∀ {n} a θ (w : Tape n) → view (cons a θ w) ≡ front a θ (view w)
    view-cons a θ w k = profile-path k , θ , W.labels w
      where
      profile-path : profile (cons a θ w) ≡ push a (profile w)
      profile-path = funExt λ { F.zero → refl ; (F.suc i) → refl }
    covers : ∀ n (r : Raw n) → view (decode n r) ≡ r
    covers zero (p , tt) k = funExt {f = profile nil} {g = p} (λ ()) k , tt
    covers (suc n) (p , θ , z) =
      view-cons (p F.zero) θ (decode n r) ∙ cong (front (p F.zero) θ) (covers n r)
      ∙ (λ k → profile-path k , θ , z)
      where
      r : Raw n
      r = (λ i → p (F.suc i)) , z
      profile-path : push (p F.zero) (r .fst) ≡ p
      profile-path = funExt λ { F.zero → refl ; (F.suc i) → refl }

  words : ∀ n d (x : Xr.I n d) → Σ[ w ∈ Tape n ] Σ[ eq ∈ (weight w ≡ d) ] W.index w eq ≡ x
  words n d ((p , eq) , z) = w , w-degree , λ k → (path k .fst , compatible k) , path k .snd
    where
    w = decode n (p , z)
    path = covers n (p , z)
    total : Raw n → ℕ
    total r = Weight.sumFin n (λ i → suc (r .fst i))
    w-degree = cong total path ∙ eq
    compatible : PathP (λ k → total (path k) ≡ d) w-degree eq
    compatible = isProp→PathP (λ _ → isSetℕ _ _) _ _

  actual-tape : ∀ {n d} (w : Tape n) (eq : weight w ≡ d) → Xr.tape n d (W.index w eq) ≡ word w
  actual-tape nil eq = funExt λ ()
  actual-tape (cons a θ w) eq = funExt λ { F.zero → refl ; (F.suc i) → funExt⁻ (actual-tape w refl) i }
