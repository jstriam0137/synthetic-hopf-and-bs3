{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.ExteriorWordCounts where

-- Ordered generator words have natural count vectors. Successive
-- coordinate decrement with a final zero test recognizes exactly that
-- vector, and every vector of a prescribed total degree has an explicit
-- word representative. The degree decrease is checked internally.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ᴺ_)
open import Cubical.Data.Nat.Properties using (+-suc; injSuc; snotz; isSetℕ)
open import Cubical.Data.Bool.Base using (Bool; false; true)
open import Cubical.Data.Bool.Properties using (false≢true)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Maybe.Base using (Maybe; nothing; just)
open import Cubical.Data.Empty as Empty using ()
import Cubical.Data.FinData.Base as Fin
import HopfInvariantOne.Algebra.ExteriorTensorBasis as E
import HopfInvariantOne.Algebra.ExteriorFreeAugmentation as Augmentation
import HopfInvariantOne.Algebra.ExteriorFreeDifferential as D
import HopfInvariantOne.Algebra.ExteriorStepSelection as Steps
import HopfInvariantOne.Algebra.ExteriorBarPrimitiveCochains as Cochains

increment : (n : ℕ) → Fin.Fin n → E.Index n → E.Index n
increment zero () a
increment (suc n) Fin.zero (k , a) = suc k , a
increment (suc n) (Fin.suc i) (k , a) = k , increment n i a

increment-degree : (n : ℕ) (i : Fin.Fin n) (a : E.Index n)
  → E.degree n (increment n i a) ≡ suc (E.degree n a)
increment-degree zero () a
increment-degree (suc n) Fin.zero a = refl
increment-degree (suc n) (Fin.suc i) (k , a) = cong (k +ᴺ_) (increment-degree n i a) ∙ +-suc k (E.degree n a)

down : (n : ℕ) → Fin.Fin n → E.Index n → Maybe (E.Index n)
down zero () a
down (suc n) Fin.zero (zero , a) = nothing
down (suc n) Fin.zero (suc k , a) = just (k , a)
down (suc n) (Fin.suc i) (k , a) = Steps.mapMaybe (k ,_) (down n i a)

down-increment : (n : ℕ) (i : Fin.Fin n) (a : E.Index n) → down n i (increment n i a) ≡ just a
down-increment zero () a
down-increment (suc n) Fin.zero a = refl
down-increment (suc n) (Fin.suc i) (k , a) = cong (Steps.mapMaybe (k ,_)) (down-increment n i a)

data DownView (n : ℕ) (i : Fin.Fin n) (a : E.Index n) : Type₀ where
  missing : down n i a ≡ nothing → DownView n i a
  found : (b : E.Index n) → down n i a ≡ just b → a ≡ increment n i b → DownView n i a

view : (n : ℕ) (i : Fin.Fin n) (a : E.Index n) → DownView n i a
view zero () a
view (suc n) Fin.zero (zero , a) = missing refl
view (suc n) Fin.zero (suc k , a) = found (k , a) refl refl
view (suc n) (Fin.suc i) (k , a) with view n i a
... | missing same = missing (cong (Steps.mapMaybe (k ,_)) same)
... | found b same restores = found (k , b) (cong (Steps.mapMaybe (k ,_)) same) (cong (k ,_) restores)

erase : {n : ℕ} {a : E.Index n} → Maybe (D.Step n a) → Maybe (E.Index n)
erase nothing = nothing
erase (just s) = just (s .D.Step.destination)

private
  erase-lift : (n k : ℕ) {a : E.Index n} (m : Maybe (D.Step n a))
    → erase (Steps.mapMaybe (Steps.liftStep n k) m) ≡ Steps.mapMaybe (k ,_) (erase m)
  erase-lift n k nothing = refl
  erase-lift n k (just s) = refl

erase-decrement : (n : ℕ) (i : Fin.Fin n) (a : E.Index n) → erase (Steps.decrement n i a) ≡ down n i a
erase-decrement zero () a
erase-decrement (suc n) Fin.zero (zero , a) = refl
erase-decrement (suc n) Fin.zero (suc k , a) = refl
erase-decrement (suc n) (Fin.suc i) (k , a) = erase-lift n k (Steps.decrement n i a)
  ∙ cong (Steps.mapMaybe (k ,_)) (erase-decrement n i a)

zero? : (n : ℕ) → E.Index n → Bool
zero? zero a = true
zero? (suc n) (zero , a) = zero? n a
zero? (suc n) (suc k , a) = false

zero-sound : (n : ℕ) (a : E.Index n) → zero? n a ≡ true → a ≡ Augmentation.zero-index n
zero-sound zero tt p = refl
zero-sound (suc n) (zero , a) p = cong (zero ,_) (zero-sound n a p)
zero-sound (suc n) (suc k , a) p = Empty.rec (false≢true p)

zero-complete : (n : ℕ) → zero? n (Augmentation.zero-index n) ≡ true
zero-complete zero = refl
zero-complete (suc n) = zero-complete n

zero-degree : (n : ℕ) (a : E.Index n) → E.degree n a ≡ zero → zero? n a ≡ true
zero-degree zero a p = refl
zero-degree (suc n) (zero , a) p = zero-degree n a p
zero-degree (suc n) (suc k , a) p = Empty.rec (snotz p)

evaluate : {A : Type₀} → (A → Bool) → Maybe A → Bool
evaluate f nothing = false
evaluate f (just a) = f a

positive-choice : (n : ℕ) (a : E.Index n) (q : ℕ) → E.degree n a ≡ suc q
  → Σ[ i ∈ Fin.Fin n ] Σ[ b ∈ E.Index n ] (a ≡ increment n i b) × (E.degree n b ≡ q)
positive-choice zero tt q p = Empty.rec (snotz (sym p))
positive-choice (suc n) (suc k , a) q p = Fin.zero , (k , a) , refl , injSuc p
positive-choice (suc n) (zero , a) q p with positive-choice n a q p
... | i , b , same , degree = Fin.suc i , (zero , b) , cong (zero ,_) same , degree

module Construction (n : ℕ) where
  module W = Cochains.Construction n

  count : (q : ℕ) → W.Word q → E.Index n
  count zero tt = Augmentation.zero-index n
  count (suc q) (i , w) = increment n i (count q w)

  count-degree : (q : ℕ) (w : W.Word q) → E.degree n (count q w) ≡ q
  count-degree zero tt = Augmentation.zero-index-degree n
  count-degree (suc q) (i , w) = increment-degree n i (count q w) ∙ cong suc (count-degree q w)

  Index : ℕ → Type₀
  Index q = Σ[ a ∈ E.Index n ] E.degree n a ≡ q

  countIndex : (q : ℕ) → W.Word q → Index q
  countIndex q w = count q w , count-degree q w

  matches : (q : ℕ) → W.Word q → E.Index n → Bool
  matches zero tt a = zero? n a
  matches (suc q) (i , w) a = evaluate (matches q w) (down n i a)

  matches-count : (q : ℕ) (w : W.Word q) → matches q w (count q w) ≡ true
  matches-count zero tt = zero-complete n
  matches-count (suc q) (i , w) = cong (evaluate (matches q w)) (down-increment n i (count q w)) ∙ matches-count q w

  matches-sound : (q : ℕ) (w : W.Word q) (a : E.Index n) → matches q w a ≡ true → a ≡ count q w
  matches-sound zero tt a p = zero-sound n a p
  matches-sound (suc q) (i , w) a p with view n i a
  ... | missing same = Empty.rec (false≢true (sym (cong (evaluate (matches q w)) same) ∙ p))
  ... | found b same restores = restores ∙ cong (increment n i)
    (matches-sound q w b (sym (cong (evaluate (matches q w)) same) ∙ p))

  matches-complete : (q : ℕ) (w : W.Word q) (a : E.Index n) → a ≡ count q w → matches q w a ≡ true
  matches-complete q w a same = cong (matches q w) same ∙ matches-count q w

  representative : (q : ℕ) (a : Index q) → Σ[ w ∈ W.Word q ] count q w ≡ a .fst
  representative zero (a , degree) = tt , sym (zero-sound n a (zero-degree n a degree))
  representative (suc q) (a , degree) with positive-choice n a q degree
  ... | i , b , restores , lowered with representative q (b , lowered)
  ... | w , same = (i , w) , cong (increment n i) same ∙ sym restores

  represented-index : (q : ℕ) (a : Index q) → countIndex q (representative q a .fst) ≡ a
  represented-index q a = Σ≡Prop (λ b → isSetℕ (E.degree n b) q) (representative q a .snd)
