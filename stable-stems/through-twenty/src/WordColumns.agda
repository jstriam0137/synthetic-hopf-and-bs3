{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module WordColumns where

-- The columns at multiples of the even letter dimension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (equivToIso; isEquiv)
open import Cubical.Foundations.Isomorphism using (isoToPath)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _·_; module PlusBis; +-zero)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Connected using (isConnected; isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.ZCohomology.Base using (coHomK; coHom; coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (rUnitₖ; _+ₖ_)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣ₖ_; _⌣_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import CohomologyCoordinates using (Coordinates; transport-coordinates; module With)
open import DividedCoordinates using (cup)
open import LoopDetection using (Killed)
open import StemSeven.TorsionTransfer using (Inverse)
import CoefficientShift as Shift
import WordClasses
import WordDiagonal
import WordTransfer
import Cubical.HITs.James.Base as J
import Cubical.HITs.SetTruncation as ST
open import Cubical.Data.Sigma using (_×_)
open import StemSeven.JamesPowers using (mul)
import EvenWordPowers
open PlusBis

module At (g : ℕ) (commute : {A : Type₀} (x y : coHom (4 + g) A) → x ⌣ y ≡ y ⌣ x) where
  module P = EvenWordPowers.For (2 + g)
  open P using (S; W; d; degree; power)
  module F = WordTransfer.On g
  open F.W using (U; X) renaming (module W to Words)
  word = fst Words.encode
  private
    connected : isConnected 2 W
    connected = subst (isConnected 2) (isoToPath (equivToIso Words.encode)) (isConnectedSubtr 2 1 F.W.c)
    u : U → coHomK d
    u = P.linear ∘ word
    letter : (x : S₊ d) → u (toSusp X x) ≡ T.∣ x ∣ₕ
    letter x = cong P.linear (Words.one x) ∙ rUnitₖ d _

  record Step (n m j : ℕ) : Type₀ where
    field
      a : W → coHomK n
      b : W → coHomK m
      pair : coHomK d → coHomK n → coHomK m
      nil : (x : coHomK d) → pair x (pt (coHomK-ptd n)) ≡ pt (coHomK-ptd m)
      e : coHomK-ptd n ≃∙ (X →∙ coHomK-ptd m ∙)
      align : (x : S) (y : coHomK n) → fst (fst (fst e) y) x ≡ pair T.∣ x ∣ₕ y
      cons : (x : S) (w : W) → b (x J.∷ w) ≡ pair T.∣ x ∣ₕ (a w) +ₖ b w
      relation : ST.∣ (λ w → pair (u w) (a (word w))) ∣₂ ≡ mul (suc j) ST.∣ (b ∘ word) ∣₂

  step : (r : ℕ) → Step (degree r) (degree (suc r)) (suc r)
  step r = record
    { a = power r ; b = power (suc r)
    ; pair = _⌣ₖ_ {n = d} {m = degree r} ; nil = ⌣ₖ-0ₖ d (degree r)
    ; e = cup d (degree r) ; align = λ _ _ → refl ; cons = P.prefix r
    ; relation = P.Even.divided commute r word }

  module WithCoefficients (p : ℕ) (A : AbGroup ℓ-zero) (h : Killed p (AbGroup→Group A)) where
    module R = F.W.At A
    private module D = WordDiagonal.On (2 + g) F.letters A
    open R.R.H.C using (H; All)
    open R using (away)

    Run : ℕ → ℕ → Type₁
    Run n m = (j : ℕ) (s : Step n m j) → Coordinates n (Step.a s) (EM∙ A n) →
      Coordinates m (Step.b s) (EM∙ A m) × (Inverse p (suc j) → isEquiv (H (suc m)))

    abstract
      run : (k : ℕ) → Run (2 + k) (d + (2 + k))
      run k j s input = output , λ inv → D.At.column k u letter pair nil e align
        (a ∘ word) (b ∘ word) (transport-coordinates Words.encode _ a (EM∙ A _) input)
        (transport-coordinates Words.encode _ b (EM∙ A _) output) j p h inv relation
        where
        open Step s
        output : Coordinates (d + (2 + k)) b (EM∙ A (d + (2 + k)))
        output = WordClasses.Step.raise A (3 + g) k a b (Shift.On.shift d k A e)
          (Shift.On.shifts d k A e) (λ f w x → cong (fst f) (cons x w ∙ cong (_+ₖ b w) (sym (align x (a w))))
            ∙ With.At.add A (3 + g + (2 + k)) f _ _) input

      idx : (r : ℕ) → degree r ≡ d + (r · d)
      idx zero = sym (+-zero d)
      idx (suc r) = +'≡+ d (degree r) ∙ cong (d +_) (idx r)

      law : (r : ℕ) → Run (degree r) (degree (suc r))
      law r = subst (Run (degree r)) (sym (+'≡+ d (degree r)))
        (subst (λ z → Run z (d + z)) (sym (idx r)) (run (2 + g + (r · d))))

      coordinates : (r : ℕ) → Coordinates (degree r) (power r) (EM∙ A (degree r))
      coordinates zero = WordClasses.First.linear A (3 + g) connected P.linear (λ _ _ → refl)
      coordinates (suc r) = fst (law r (suc r) (step r) (coordinates r))

      column : (r : ℕ) → Inverse p (2 + r) → isEquiv (H (suc (degree (suc r))))
      column r = snd (law r (suc r) (step r) (coordinates r))
