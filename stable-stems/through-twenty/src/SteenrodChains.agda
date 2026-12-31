{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SteenrodChains where

-- Finite strands of free Steenrod modules. A column is a list of
-- letters (a generator and a word). Repetitions cancel in characteristic
-- two. Only the contracting homotopy is arbitrary on the basis.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _∸_; _·_; _≡ᵇ_; _<ᵇ_)
open import Cubical.Data.Bool.Base using (Bool; false; true; _and_; if_then_else_)
open import Cubical.Data.List using (List; []; _∷_; _++_)
open import Cubical.Data.Sum.Base using (inl; inr)
import Cubical.Data.Unit.Base
open import HopfInvariantOne.Algebra.AdmissibleWords public using (Word; degree; Admissible)
open import HopfInvariantOne.Algebra.BooleanReflection using (half; lucas6; choose₂)
open import HopfInvariantOne.Algebra.LucasParity using (lucas6-below64)
open import HopfInvariantOne.Algebra.AdemRewriting using
  (Combination; single; zero-sum; _⊞_; scan; Redex; remove-zero; replace-pair; under;
   Branch; enumerate; select; summands; next-word; bind)

infix 6 _#_
data Key : Type where
  _#_ : ℕ → Word → Key

index : Key → ℕ
index (i # _) = i

label : Key → Word
label (_ # w) = w

Chain = List Key
Rows = ℕ → Chain
Matrix = Key → Chain

record Profile : Type where
  constructor profile
  field
    count : ℕ
    shift : ℕ → ℕ
  weight : Key → ℕ
  weight (i # w) = shift i + degree w
open Profile public

sameWord : Word → Word → Bool
sameWord [] [] = true
sameWord [] (_ ∷ _) = false
sameWord (_ ∷ _) [] = false
sameWord (x ∷ s) (y ∷ t) = (x ≡ᵇ y) and sameWord s t

same : Key → Key → Bool
same (i # w) (j # v) = (i ≡ᵇ j) and sameWord w v

toggle : Key → Chain → Chain
toggle k [] = k ∷ []
toggle k (l ∷ ls) = if same k l then ls else l ∷ toggle k ls

parity : Chain → Chain
parity [] = []
parity (k ∷ ks) = toggle k (parity ks)

isEmpty : Chain → Bool
isEmpty [] = true
isEmpty (_ ∷ _) = false

apply : Matrix → Chain → Chain
apply f [] = []
apply f (k ∷ ks) = f k ++ apply f ks

-- Use six Lucas bits on small coefficients. A fallback keeps this
-- evaluator valid for words of arbitrary degree.
choose : ℕ → ℕ → Bool
choose a b = if b <ᵇ 64 then lucas6 a b else choose₂ a b

private
  quick : (a b : ℕ) (u : Bool) → (u ≡ (b <ᵇ 64)) →
    (if u then lucas6 a b else choose₂ a b) ≡ choose₂ a b
  quick a b false p = refl
  quick a b true p = lucas6-below64 a b (subst Cubical.Data.Bool.Base.Bool→Type p Cubical.Data.Unit.Base.tt)

branches : ∀ {w} (r : Redex w) → Combination (Branch r)
branches (remove-zero w) = single Cubical.Data.Unit.Base.tt
branches (replace-pair a b w p) = enumerate (suc (half a)) λ j q →
  select (choose (b ∸ suc j) (a ∸ (2 · j))) (j , q)
branches (under _ r) = branches r

correct : ∀ {w} (r : Redex w) → branches r ≡ summands r
correct (remove-zero w) = refl
correct (replace-pair a b w p) i = enumerate (suc (half a)) λ j q →
  select (quick (b ∸ suc j) (a ∸ (2 · j)) _ refl i) (j , q)
correct (under _ r) = correct r

-- Every fuel setting preserves evaluation. A short run can leave
-- unreduced terms, which the certificate has to handle explicitly.
reduce : ℕ → Word → Combination Word
reduce zero w = single w
reduce (suc m) w with scan w
... | inl _ = single w
... | inr r = bind (branches r) λ k → reduce m (next-word r k)

merge : ℕ → Combination Word → Chain → Chain
merge i zero-sum l = l
merge i (single w) l = toggle (i # w) l
merge i (u ⊞ v) l = merge i u (merge i v l)

multiply : ℕ → Word → Chain → Chain
multiply f w [] = []
multiply f w ((i # t) ∷ ts) = merge i (reduce f (w ++ t)) (multiply f w ts)

column : Rows → Matrix
column r (i # w) = multiply 16 w (r i)

all : (Key → Bool) → Chain → Bool
all f [] = true
all f (k ∷ ks) = f k and all f ks

good : Profile → ℕ → Key → Bool
good P u (i # w) = (i <ᵇ count P) and ((shift P i + degree w) ≡ᵇ u)

-- 'admissible' is only required when the homotopy reads a key.
fits : ℕ → Word → Bool
fits a [] = true
fits a (b ∷ v) = (b + b) <ᵇ suc a

admissible : Word → Bool
admissible [] = true
admissible (a ∷ w) = (0 <ᵇ a) and (fits a w and admissible w)

basis : Profile → ℕ → Key → Bool
basis P u k = good P u k and admissible (label k)

underBound : ℕ → (ℕ → Bool) → Bool
underBound zero p = true
underBound (suc m) p = p m and underBound m p

-- Enumerate exactly the admissible words of bounded weight.
onWords : ℕ → ℕ → ℕ → (Word → Bool) → Bool
onWords zero cap d p = p []
onWords (suc m) cap d p = p [] and underBound cap λ a →
  if a <ᵇ d then onWords m (half (suc a)) (d ∸ suc a) (λ w → p (suc a ∷ w)) else true

check : Profile → ℕ → (Key → Bool) → Bool
check P D p = underBound (count P) λ i → let d = D ∸ shift P i in
  if shift P i <ᵇ suc D then onWords d d d (λ w → p (i # w)) else true

module Step (A B C : Profile) (d e : Rows) (h k : Matrix) where
  test : Key → Bool
  test b = let y = column d b
               z = k b
               u = weight B b
           in all (basis A u) y and (all (good C u) z and
                isEmpty (parity (b ∷ (apply h y ++ apply (column e) z))))

  cycle : ℕ → Bool
  cycle i = all (good B (shift C i)) (e i) and isEmpty (parity (apply (column d) (e i)))
