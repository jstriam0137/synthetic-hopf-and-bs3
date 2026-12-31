{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SteenrodDataInduction where

-- The usual generation lemma has a proposition-valued target.
-- A checked list of distinct admissible words and its dual family
-- permit induction with data, for example to select representatives
-- equipped with nullhomotopies.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true; _and_)
open import Cubical.Data.Nat using (ℕ; suc; _≡ᵇ_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.List.Base using ([]; _∷_; List)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word; degree)
open import SteenrodChains using (admissible)
open import SteenrodBasisCoverage using (True; admissible-sound)
open import SteenrodCoefficient using (module Window; All; pool)
open import AdamsTerms using (H; module At)
import SingleEMBasis
import ProbeDecoder
open IsGroupHom

equal : Word → Word → Bool
equal [] [] = true
equal (a ∷ x) (b ∷ y) = (a ≡ᵇ b) and equal x y
equal _ _ = false

keep : Bool → Word → List Word → List Word
keep true w l = w ∷ l
keep false w l = l

select : Word → List Word → List Word
select w [] = []
select w (v ∷ l) = keep (equal v w) v (select w l)

Checked : ℕ → Type
Checked k = All (λ w → True (admissible w) × (degree w ≡ k) × (select w (pool k) ≡ w ∷ [])) (pool k)

module In (n k : ℕ) (bound : k < suc n) (checked : Checked k) where
  open Window n k
  private
    module V = AbGroupStr (snd (H X (suc d)))
    module D = ProbeDecoder.At (H X (suc d)) (At.red-two X (suc d)) using (Entry; decode; scale)
    module S = SingleEMBasis.Window n k bound using (extend; generate)
    dual : Word → Test
    dual v = fst (extend S.extend (equal v))
    entries : List Word → List D.Entry
    entries [] = []
    entries (w ∷ l) = (point w , dual w) ∷ entries l
    sum : List Word → fst (H X (suc d))
    sum [] = V.0g
    sum (w ∷ l) = point w V.+ sum l
    evaluate : AbGroupHom (H X (suc d)) (H X (suc d))
    evaluate = D.decode (entries (pool k))
    Correct : Word → Type
    Correct w = fst evaluate (point w) ≡ point w

    abstract
      value : (w : Word) → True (admissible w) → degree w ≡ k →
        (l : List Word) → fst (D.decode (entries l)) (point w) ≡ sum (select w l)
      value w a e [] = refl
      value w a e (v ∷ l) =
        cong₂ V._+_ (cong (D.scale (point v))
          (snd (extend S.extend (equal v)) w (admissible-sound w a) e)) (value w a e l)
        ∙ fold (equal v w)
        where
        fold : (b : Bool) → D.scale (point v) b V.+ sum (select w l) ≡ sum (keep b v (select w l))
        fold false = V.+IdL (sum (select w l))
        fold true = refl

      columns : (l : List Word) →
        All (λ w → True (admissible w) × (degree w ≡ k) × (select w (pool k) ≡ w ∷ [])) l →
        All Correct l
      columns [] h = tt
      columns (w ∷ l) ((a , e , p) , h) =
        (value w a e (pool k) ∙ cong sum p ∙ V.+IdR (point w)) , columns l h

      identity : (x : fst (H X (suc d))) → fst evaluate x ≡ x
      identity = all S.generate (λ z → fst evaluate z ≡ z) (λ _ → V.is-set _ _)
        (pres1 (snd evaluate)) (λ x y a b → pres· (snd evaluate) x y ∙ cong₂ V._+_ a b)
        (columns (pool k) checked)

  -- The same checked list also supplies finite coordinates. Keep the
  -- equality abstract to avoid recomputing word reductions in clients.
  abstract
    decoder : Σ[ l ∈ List D.Entry ] ((x : fst (H X (suc d))) → fst (D.decode l) x ≡ x)
    decoder = entries (pool k) , identity

  module For (P : fst (H X (suc d)) → Type) (neutral : P V.0g)
    (plus : (x y : fst (H X (suc d))) → P x → P y → P (x V.+ y)) where
    private
      part : (x : fst (H X (suc d))) → P x → (i : Bool) → P (D.scale x i)
      part x a false = neutral
      part x a true = a

      collect : (l : List Word) → All (λ w → P (point w)) l →
        (x : fst (H X (suc d))) → P (fst (D.decode (entries l)) x)
      collect [] h x = neutral
      collect (w ∷ l) (a , h) x = plus (D.scale (point w) (fst (dual w) x))
        (fst (D.decode (entries l)) x) (part (point w) a (fst (dual w) x)) (collect l h x)

    abstract
      induce : All (λ w → P (point w)) (pool k) → (x : fst (H X (suc d))) → P x
      induce h x = subst P (identity x) (collect (pool k) h x)
