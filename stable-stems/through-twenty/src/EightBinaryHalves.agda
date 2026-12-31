{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EightBinaryHalves where

-- The comparison S⁸ → fib(H₉) has 2-divisible kernel up to
-- degree 29. No hypotheses about the unknown unstable groups.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import FibreCohomology using (fibre; down)
open import LoopDetection using (Mod)
open import EightLetterComparison using (James; Agreement)
open import EightLetterFibre using (X)
import EightLetterFibre
import EighthCorrection
import EightLetterRestriction as R
import NineJamesDetection as Detection
import EightBinaryColumns

module On (h : James) (p : Agreement h) where
  open EightLetterFibre.On h p using (module F; module G; j)
  module C = EighthCorrection.On h p
  module N = Detection.For G.fib (isConnectedSubtr 4 19 C.stage-connectivity) using (halves)
  A = π'Gr 24 X
  i = G.A→B 24

  abstract
    high : Mod 2 G.fib 29
    high Z two = fibre (fst j) (isConnectedSubtr 3 6 C.target-connectivity) Z 29
      (isEquiv→isEmbedding (R.restriction (fst h) refl (fst j) (λ _ → refl) Z 30
        (EightBinaryColumns.On.embedding h (snd p) Z two))) (pt F.fib)

    divide : (x : fst A) → isInKer i x →
      T.∥ Σ[ y ∈ fst A ] isInKer i y × (pos 2 ℤ[ A ]· y ≡ x) ∥₁
    divide x r = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (u , w) → fst (G.fib→A 24) u , G.Im-fib→A⊂Ker-A→B 24 _ T.∣ u , refl ∣₁ ,
        sym (homPresℤ· (G.fib→A 24) u (pos 2)) ∙ cong (fst (G.fib→A 24)) w ∙ t })
        (N.halves 22 (λ Z a → down Z 25 (down Z 26 (down Z 27 (down Z 28 (high Z a))))) v) })
        (G.Ker-A→B⊂Im-fib→A 24 x r)
