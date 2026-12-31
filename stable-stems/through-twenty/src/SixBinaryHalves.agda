{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixBinaryHalves where

-- Two-divisibility and two-torsion in the last two relative groups
-- needed for E₆ on the sixteenth diagonal.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Functions.Embedding using (isEmbedding; isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import LoopDetection using (Mod)
open import FibreCohomology using (fibre)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Homotopy.Group.Base using (1π')
import SevenRestriction as R
import NineJamesDetection as Detection
import JamesCupLift
import SixthFibre
import SixBinaryColumns
import LoopCancellation
module Cup = JamesCupLift.At 4

module On (h : Cup.James) (p : Cup.Agreement R.encode R.u h) where
  module I₀ = SixthFibre.On h p
  module G = I₀.G
  module D = I₀.D
  X = π'Gr 21 (S₊∙ 6)
  include = G.A→B 21
  abstract
    high : Mod 2 G.fib 22
    high Z two = fibre (fst D.j) (isConnectedSubtr 3 4 D.first) Z 22
      (isEquiv→isEmbedding (R.restriction (fst h) refl (fst D.j) (λ _ → refl) Z 23
        (SixBinaryColumns.On.embedding h I₀.pulls Z two))) (pt I₀.F.fib)

    cancel : (x : fst (π'Gr 20 G.fib)) →
      pos 2 ℤ[ π'Gr 20 G.fib ]· x ≡ 1π' 21 → x ≡ 1π' 21
    cancel = LoopCancellation.For.cancel G.fib (isConnectedSubtr 4 13 I₀.connected) 19 high

    divide : (x : fst X) → isInKer include x →
      T.∥ Σ[ y ∈ fst X ] isInKer include y × (pos 2 ℤ[ X ]· y ≡ x) ∥₁
    divide x r = T.rec T.squash₁ (λ { (v , t) → T.map
      (λ { (u , w) → fst (G.fib→A 21) u , G.Im-fib→A⊂Ker-A→B 21 _ T.∣ u , refl ∣₁ ,
        sym (homPresℤ· (G.fib→A 21) u (pos 2)) ∙ cong (fst (G.fib→A 21)) w ∙ t })
        (Detection.For.halves G.fib (isConnectedSubtr 4 13 I₀.connected) 19 high v) })
        (G.Ker-A→B⊂Im-fib→A 21 x r)
