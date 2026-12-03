{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.AdmissibleWordSuspension where

-- Suspension stability for all literal admissible words in their full
-- weak-excess range.  The equality is a path of pairs (output degree,
-- *pointed mapping space*); thus it retains the complete basepoint paths.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.List using ([]; _∷_)
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Relation.Nullary using (Dec; yes; no)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (subst-EM-0ₖ)
open import HopfInvariantOne.Algebra.AdmissibleWords
open import HopfInvariantOne.SteenrodSource.AdmissibleEvaluation using (Within; limited-within)
import HopfInvariantOne.SteenrodSource.AdmissibleEvaluation as Graded
open import HopfInvariantOne.Geometry.CircleSuspensionStability using
  (Sq∙; cup-suspend; stability-degree-map; Sq-suspension-stability)
open import HopfInvariantOne.SteenrodSource.LinearCartanAll using (linear-output-degree)

open PlusBis

MapClass : ∀ {ℓ} → Pointed ℓ → Type ℓ
MapClass X = Σ[ m ∈ ℕ ] X →∙ EM∙ ℤ/2 m

choose-square : ∀ m a → Dec (a ≤ m) → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 (a +' m)
choose-square m a (yes p) = Sq∙ m a p
choose-square m a (no _) = (λ _ → pt (EM∙ ℤ/2 (a +' m))) , refl

sq-map : ∀ m a → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 (a +' m)
sq-map m a = choose-square m a (≤Dec a m)

in-range : ∀ m a (p : a ≤ m) → sq-map m a ≡ Sq∙ m a p
in-range m a p = cases (≤Dec a m)
  where
  cases : (t : Dec (a ≤ m)) → choose-square m a t ≡ Sq∙ m a p
  cases (yes q) = cong (Sq∙ m a) (isProp≤ q p)
  cases (no ne) = Empty.rec (ne p)

step : ∀ {ℓ} {X : Pointed ℓ} → ℕ → MapClass X → MapClass X
step a (m , f) = (a +' m) , (sq-map m a ∘∙ f)

word : ∀ {ℓ} {X : Pointed ℓ} → Word → MapClass X → MapClass X
word [] x = x
word (a ∷ w) x = step a (word w x)

word-degree : ∀ {ℓ} {X : Pointed ℓ} w (x : MapClass X)
  → word w x .fst ≡ x .fst + degree w
word-degree [] x = sym (+-zero (x .fst))
word-degree (a ∷ w) x = +'≡+ a _ ∙ cong (a +_) (word-degree w x)
  ∙ +-assoc a (x .fst) (degree w) ∙ cong (_+ degree w) (+-comm a (x .fst))
  ∙ sym (+-assoc (x .fst) a (degree w))

suspend : ∀ {ℓ} {X : Pointed ℓ} → MapClass X → MapClass (Susp∙ (typ X))
suspend (m , f) = suc m , cup-suspend m f

-- Degree transport agrees with actual postcomposition in the pointed
-- mapping space. The chosen transport's basepoint proof is accounted for.
uncast : ∀ {ℓ} {X : Pointed ℓ} {m k} (p : m ≡ k) (f : X →∙ EM∙ ℤ/2 m)
  → Path (MapClass X) (k , ((subst (EM ℤ/2) p , subst-EM-0ₖ p) ∘∙ f)) (m , f)
uncast {X = X} {m} = J (λ k p → (f : X →∙ EM∙ ℤ/2 m)
  → Path (MapClass X) (k , ((subst (EM ℤ/2) p , subst-EM-0ₖ p) ∘∙ f)) (m , f))
  (λ f → cong (m ,_) (→∙Homogeneous≡ (isHomogeneousEM m) (funExt (λ x → transportRefl (f .fst x)))))

step-stability : ∀ {ℓ} {X : Pointed ℓ} a (x : MapClass X) → a ≤ x .fst
  → step a (suspend x) ≡ suspend (step a x)
step-stability a (m , f) p =
  cong ((a +' suc m) ,_) (cong (_∘∙ cup-suspend m f) (in-range (suc m) a (≤-suc p))
    ∙ Sq-suspension-stability m a p (≤-suc p) f)
  ∙ uncast (linear-output-degree m a) (cup-suspend (a +' m) (Sq∙ m a p ∘∙ f))
  ∙ cong (λ sq → suc (a +' m) , cup-suspend (a +' m) (sq ∘∙ f)) (sym (in-range m a p))

word-stability : ∀ {ℓ} {X : Pointed ℓ} w (x : MapClass X) → Within (x .fst) w
  → word w (suspend x) ≡ suspend (word w x)
word-stability [] x within = refl
word-stability (a ∷ w) x within = cong (step a) (word-stability w x (within .snd))
  ∙ step-stability a (word w x) (subst (a ≤_) (sym (word-degree w x)) (within .fst))

pullback : ∀ {ℓ ℓ'} {X : Pointed ℓ} {Y : Pointed ℓ'} → X →∙ Y → MapClass Y → MapClass X
pullback f (m , g) = m , (g ∘∙ f)

pull-word : ∀ {ℓ ℓ'} {X : Pointed ℓ} {Y : Pointed ℓ'} (f : X →∙ Y) w (x : MapClass Y)
  → pullback f (word w x) ≡ word w (pullback f x)
pull-word f [] x = refl
pull-word f (a ∷ w) x = cong ((a +' word w x .fst) ,_)
  (∘∙-assoc (sq-map (word w x .fst) a) (word w x .snd) f) ∙ cong (step a) (pull-word f w x)

-- The pointed representatives forget to exactly the homogeneous evaluation
-- on actual mod-two cohomology classes, including the unstable zero case.
underlying : ∀ {ℓ} {X : Pointed ℓ} → MapClass X → Graded.Construction.Class (typ X)
underlying (m , f) = m , ∣ f .fst ∣₂

step-underlying : ∀ {ℓ} {X : Pointed ℓ} a (x : MapClass X)
  → underlying (step a x) ≡ Graded.Construction.apply-square (typ X) a (underlying x)
step-underlying {X = X} a (m , f) = cases (≤Dec a m)
  where
  module T = Graded.Construction.T (typ X)
  cases : (t : Dec (a ≤ m)) → Path (Graded.Construction.Class (typ X))
    (a +' m , ∣ (λ x → choose-square m a t .fst (f .fst x)) ∣₂)
    (a +' m , T.unstable m a .fst ∣ f .fst ∣₂)
  cases (yes p) = cong ((a +' m) ,_) (sym (T.unstable-below m a p ∣ f .fst ∣₂))
  cases (no ne) = cong ((a +' m) ,_) (sym (T.unstable-above m a ne ∣ f .fst ∣₂))

word-underlying : ∀ {ℓ} {X : Pointed ℓ} w (x : MapClass X)
  → underlying (word w x) ≡ Graded.Construction.homogeneous-word (typ X) w (underlying x)
word-underlying [] x = refl
word-underlying {X = X} (a ∷ w) x = step-underlying a (word w x)
  ∙ cong (Graded.Construction.apply-square (typ X) a) (word-underlying w x)

module Universal (n : ℕ) where
  fundamental : ∀ k → MapClass (EM∙ ℤ/2 k)
  fundamental k = k , id∙ (EM∙ ℤ/2 k)

  suspension-map : Susp∙ (EM ℤ/2 n) →∙ EM∙ ℤ/2 (suc n)
  suspension-map = cup-suspend n (id∙ (EM∙ ℤ/2 n))

  base-suspension : pullback suspension-map (fundamental (suc n)) ≡ suspend (fundamental n)
  base-suspension i = suc n , ∘∙-idʳ {A = Susp∙ (EM ℤ/2 n)} {B = EM∙ ℤ/2 (suc n)} suspension-map i

  -- Evaluation of Sq^w on iota_(n+1), pulled back to Sigma K_n by the
  -- specified actual universal suspension map, is the suspension of the
  -- evaluation on iota_n. No Serre transgression is asserted here.
  admissible-suspension : (w : Limited n)
    → pullback suspension-map (word (w .fst) (fundamental (suc n)))
      ≡ suspend (word (w .fst) (fundamental n))
  admissible-suspension (w , h , e) = pull-word suspension-map w (fundamental (suc n))
    ∙ cong (word {X = Susp∙ (EM ℤ/2 n)} w) base-suspension
    ∙ word-stability w (fundamental n) (limited-within n w h e)

  actual-evaluation : ∀ k w → underlying (word w (fundamental k)) ≡ Graded.Universal.generator k w
  actual-evaluation k w = word-underlying w (fundamental k)
