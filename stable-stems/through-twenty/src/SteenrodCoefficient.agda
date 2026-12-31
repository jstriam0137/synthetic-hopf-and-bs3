{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SteenrodCoefficient where

-- A linear functional on the stable range of a single K(𝔽₂,n)
-- can be checked on arbitrary words by a finite Adem computation.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Nat using (ℕ; suc; _+_; inj-m+; discreteℕ)
open import Cubical.Data.List.Base using ([]; _∷_; List)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Relation.Nullary using (yes)
open import HopfInvariantOne.Algebra.AdemRewriting using (scan)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word; Admissible; degree)
open import HopfInvariantOne.Algebra.AugmentedTensorContraction using (Scalars)
open import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal using (output)
import HopfInvariantOne.Geometry.StableReducedWordInclusion as Stable
import FreeBinaryFamily as Free
import HopfInvariantOne.Algebra.AdemWordCancellation as Cancel
open import HopfInvariantOne.Algebra.BoundedAdmissibleCandidates using (Member; here; next; enumerates; candidates)
open import AdamsTerms using (H; module At)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open IsGroupHom
module B = AbGroupStr (snd Scalars)

twice : (x : Bool) → x B.+ x ≡ false
twice true = refl
twice false = refl

All : (Word → Type) → List Word → Type
All P [] = Unit
All P (w ∷ ws) = P w × All P ws

lookup : {P : Word → Type} {w : Word} {ws : List Word} → Member w ws → All P ws → P w
lookup here z = fst z
lookup (next i) z = lookup i (snd z)

pool : ℕ → List Word
pool k = candidates k k (k + k)

module Window (n k : ℕ) where
  X = EM∙ ℤ/2 (suc n)
  d = n + k
  u = ∣ idfun∙ X ∣₂
  module A = At X
  module R = Cancel.At.With A.V A.M.action A.two (fst (A.R.embed (suc n)) u)
  module G = AbGroupStr (snd A.V)
  Words = Σ[ w ∈ Word ] Admissible w × (n + degree w ≡ d)
  point : Word → fst (H X (suc d))
  point w = fst (A.project d) (R.value w)
  source : Words → fst (H X (suc d))
  source w = point (fst w)
  module Basis = Free.At Words (H X (suc d)) source
  Test = AbGroupHom (H X (suc d)) Scalars
  probe : Test → AbGroupHom A.V Scalars
  probe χ = compGroupHom (A.project d) χ
  read : Test → Word → Bool
  read χ w = fst (probe χ) (R.value w)

  Acts : Test → (Word → Bool) → Type₀
  Acts χ weight = (w : Word) → Admissible w → degree w ≡ k → read χ w ≡ weight w

  abstract
    extend : Basis.Extend → (weight : Word → Bool) → Σ[ χ ∈ Test ] Acts χ weight
    extend ext weight = fst m , λ w a e → snd m (w , a , cong (n +_) e)
      where
      m : Σ[ χ ∈ Test ] ((t : Words) → fst χ (source t) ≡ weight (fst t))
      m = ext Scalars twice (λ t → weight (fst t))

    all : Basis.Generate → (P : fst (H X (suc d)) → Type₀) → ((x : fst (H X (suc d))) → isProp (P x))
      → let module F = AbGroupStr (snd (H X (suc d))) in
        P F.0g → ((x y : fst (H X (suc d))) → P x → P y → P (x F.+ y))
        → All (λ w → P (point w)) (pool k) → (x : fst (H X (suc d))) → P x
    all gen P prop z plus q = gen P prop z plus
      (λ { (w , a , e) → lookup {P = λ w → P (point w)} (enumerates k w a (inj-m+ {m = n} e)) q })

    unique : Basis.Generate → (f g : Test) → All (λ w → read f w ≡ read g w) (pool k)
      → (x : fst (H X (suc d))) → fst f x ≡ fst g x
    unique gen f g = all gen (λ x → fst f x ≡ fst g x) (λ _ → B.is-set _ _)
      (pres1 (snd f) ∙ sym (pres1 (snd g)))
      (λ x y a b → pres· (snd f) x y ∙ cong₂ B._+_ a b ∙ sym (pres· (snd g) x y))

    zero-on : Basis.Generate → (f : Test) → All (λ w → read f w ≡ false) (pool k)
      → (x : fst (H X (suc d))) → fst f x ≡ false
    zero-on gen f = all gen (λ x → fst f x ≡ false) (λ _ → B.is-set _ _)
      (pres1 (snd f)) (λ x y a b → pres· (snd f) x y ∙ cong₂ B._+_ a b)

    on-point : (w : Word) (e : output (suc n) w ≡ suc d) →
      subst (λ j → fst (H X j)) e (A.R.reduced-word (suc n) w u) ≡ point w
    on-point w e = sym (A.retract d y) ∙ cong (fst (A.project d))
      (sym (λ i → fst (A.R.embed (e i))
        (subst-filler (λ j → fst (H X j)) e (A.R.reduced-word (suc n) w u) i))
        ∙ A.R.word-agrees (suc n) w u)
      where
      y : fst (H X (suc d))
      y = subst (λ j → fst (H X j)) e (A.R.reduced-word (suc n) w u)

  module Read (χ : Test) (weight : Word → Bool) (basis : Acts χ weight) where
   abstract

    project : (w : Word) (e : output (suc n) w ≡ suc d) →
      fst χ (subst (λ j → fst (H X j)) e (A.R.reduced-word (suc n) w u)) ≡ read χ w
    project w e = cong (fst χ) (on-point w e)

    word : (w : Word) (e : output (suc n) w ≡ suc d) → Admissible w →
      fst χ (subst (λ j → fst (H X j)) e (A.R.reduced-word (suc n) w u)) ≡ weight w
    word w e a = project w e ∙ basis w a
      (inj-m+ {m = suc n} (sym (Stable.output-degree (suc n) w) ∙ e))

   sum : List Word → Bool
   sum [] = false
   sum (w ∷ ws) = weight w B.+ sum ws

   Good : List Word → Type
   Good [] = Unit
   Good (w ∷ ws) = Admissible w × (degree w ≡ k) × Good ws

   abstract
    linear : (ws : List Word) → Good ws → fst (probe χ) (R.read ws) ≡ sum ws
    linear [] _ = pres1 (snd (probe χ))
    linear (w ∷ ws) (a , p , q) = pres· (snd (probe χ)) (R.value w) (R.read ws)
      ∙ cong₂ B._+_ (basis w a p) (linear ws q)

    evaluate : (fuel : ℕ) (w : Word) → Good (Cancel.normal-parity fuel (w ∷ [])) →
      read χ w ≡ sum (Cancel.normal-parity fuel (w ∷ []))
    evaluate fuel w good = cong (fst (probe χ)) (sym (G.+IdR _) ∙ sym (R.sound fuel (w ∷ [])))
      ∙ linear (Cancel.normal-parity fuel (w ∷ [])) good

   check : (ws : List Word) → Good ws ⊎ Unit
   check [] = inl tt
   check (w ∷ ws) with scan w | discreteℕ (degree w) k | check ws
   ... | inl a | yes e | inl g = inl (a , e , g)
   ... | _ | _ | _ = inr tt

   Pass : {P : Type} → P ⊎ Unit → Type
   Pass (inl _) = Unit
   Pass (inr _) = ⊥

   pass : {P : Type} (x : P ⊎ Unit) → Pass x → P
   pass (inl y) _ = y
   pass (inr _) ()

   accepted : (fuel : ℕ) (w : Word) → Type
   accepted fuel w = Pass (check (Cancel.normal-parity fuel (w ∷ [])))

   bit : (fuel : ℕ) (w : Word) → Bool
   bit fuel w = sum (Cancel.normal-parity fuel (w ∷ []))

   abstract
    compute : (fuel : ℕ) (w : Word) → accepted fuel w → read χ w ≡ bit fuel w
    compute fuel w q = evaluate fuel w (pass (check (Cancel.normal-parity fuel (w ∷ []))) q)
