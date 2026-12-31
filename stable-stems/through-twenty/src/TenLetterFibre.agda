{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TenLetterFibre where

-- The fibre of the comparison S¹⁰ → fib(H₂ : ΩS¹¹ → ΩS²¹)
-- has trivial π₂₇ and its π₂₈ is killed by 3. This is precisely
-- the correction to exactness needed on the eighteenth diagonal.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed

private module AcyclicRange where
  -- For a simply connected type, convert a cohomology bound for all
  -- coefficients into connectivity and the lower homotopy gaps.
  open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
  open import Cubical.Homotopy.Connected using (isConnected)
  open import Cubical.Homotopy.Group.Base using (π')
  open import SixFibreDetection using (All; detect)
  open import FibreCohomology using (down)
  import TripleCriterion

  abstract
    below : (X : Pointed₀) (n k : ℕ) → All X (k + n) → All X n
    below X n zero h = h
    below X n (suc k) h = below X n k (λ A → down A (k + n) (h A))

  module At (X : Pointed₀) (c : isConnected 3 (typ X)) where
    abstract
      raise : (n : ℕ) → All X (suc n) → isConnected (suc (suc (suc n))) (typ X)
      raise zero a = c
      raise (suc n) a = TripleCriterion.higher X (suc n)
        (raise n (λ U → down U (suc n) (a U))) (detect (suc n) X c a)

      gap : (n k : ℕ) → All X (k + suc n) → isContr (π' (suc n) X)
      gap n k h = detect n X c (below X (suc n) k h)

open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (fiberProjIso)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'-comm; 1π')
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import FibreCohomology using (fibre; down)

open import SixFibreDetection using (All)
open import TenLetterComparison using (James; Agreement)
import JamesBottomLift as Lift
import TenLetterRestriction as R
import TenLetterObstruction
import TenLetterColumns
import TorsionRestriction
import TorsionDetection
open IsGroupHom

X = S₊∙ 10
Z = Ω (S₊∙ 21)
σ = toSuspPointed X

module On (h : James) (p : Agreement h) where
  module F = π'LES h
  j = Lift.FibreLift.lift h σ (fst p)
  module G = π'LES j
  include = G.A→B 27
  private
    H = π'Gr 27 G.fib
    A = Group→AbGroup H (π'-comm 26 {A = G.fib})
    module R' = TorsionRestriction.On A
    comparison = TenLetterColumns.On.embedding h (snd p)
    abstract
      projection : isConnectedFun 20 (λ (a : typ F.fib) → fst a)
      projection x = isConnectedRetractFromIso 20
        (invIso (fiberProjIso _ (λ x → fst h x ≡ refl) x))
        (isConnectedPath 20 (isConnectedPath 21 (sphereConnected 21) _ _) _ _)

      first : isConnected 11 (typ F.fib)
      first = connectedFunPresConnected 11 {f = fst}
        (isConnectedPath 11 (sphereConnected 11) _ _) (isConnectedFunSubtr 11 9 _ projection)

      second : isConnected 19 (typ G.fib)
      second = isConnectedFunCancel' (fst j) fst 19 projection
        (isConnectedFunSubtr 19 1 _ (isConnectedσ 9 {A = X} (sphereConnected 10))) (pt F.fib)

      acyclic : All G.fib 27
      acyclic B = fibre (fst j) (isConnectedSubtr 3 8 first) B 27
        (isEquiv→isEmbedding (R.restriction (fst h) refl (fst j) (λ _ → refl)
          B 28 (comparison B))) (pt F.fib)

      bound : R'.At.Bound 28 G.fib
      bound = R'.At.fibre 28 (fst j) (isConnectedSubtr 3 8 first)
        (R.restriction (fst h) refl (fst j) (λ _ → refl) A 28 (comparison A))
        (TenLetterObstruction.On.restriction h (snd p) A (fst j) (λ _ → refl))
        (pt F.fib) (pt G.fib)

    module D = AcyclicRange.At G.fib (isConnectedSubtr 3 16 second)

  abstract
    target : isConnected 11 (typ F.fib)
    target = first

    connected : isConnected 29 (typ G.fib)
    connected = D.raise 26 acyclic

    eighteen : isContr (π' 18 G.fib)
    eighteen = D.gap 17 9 acyclic

    twenty-six : isContr (π' 26 G.fib)
    twenty-six = D.gap 25 1 acyclic

    twenty-seven : isContr (π' 27 G.fib)
    twenty-seven = D.gap 26 0 acyclic

    period : (x : fst H) → pos 3 ℤ[ H ]· x ≡ 1π' 28
    period = TorsionDetection.With.annihilate A 27 G.fib (isConnectedSubtr 3 16 second)
      acyclic bound idGroupHom

    onto : isSurjective include
    onto x = G.Ker-B→fib⊂Im-A→B 26 x (isContr→isProp twenty-seven _ _)

    kernel : (x : π' 28 X) → isInKer include x → pos 3 ℤ[ π'Gr 27 X ]· x ≡ 1π' 28
    kernel x r = T.rec (S.squash₂ _ _) (λ { (v , t) → cong (pos 3 ℤ[ π'Gr 27 X ]·_) (sym t)
      ∙ sym (homPresℤ· (G.fib→A 27) v (pos 3)) ∙ cong (fst (G.fib→A 27)) (period v)
      ∙ pres1 (snd (G.fib→A 27)) }) (G.Ker-A→B⊂Im-fib→A 27 x r)
