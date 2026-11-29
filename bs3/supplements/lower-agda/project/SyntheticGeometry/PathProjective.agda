{-# OPTIONS --safe --cubical --guardedness #-}
module SyntheticGeometry.PathProjective where

-- Concrete finite projective stages for any pointed type B. Coordinates
-- are iterated joins of the actual path spaces b₀ = b. No supplied chart
-- invariant is needed: the tautological fibres are actual path torsors.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Foundations.Pointed.Base
open import Cubical.Data.Nat
open import Cubical.Data.Sequence.Base
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Functions.Fibration as Fibration using ()
import Cubical.HITs.Join as J
import Cubical.HITs.Pushout as P
import Cubical.HITs.SequentialColimit.Base as S
import Cubical.HITs.Susp.Base as Susp
import Cubical.HITs.Truncation as Trunc
open import Cubical.Homotopy.Connected
open import SyntheticGeometry.SigmaConstructions
open import SyntheticGeometry.SequentialContraction

private
  variable
    ℓ : Level

module Projective (B : Type ℓ) (b₀ : B) where

  coordinates : ℕ → B → Type ℓ
  coordinates zero b = b₀ ≡ b
  coordinates (suc n) b = J.join (coordinates n b) (b₀ ≡ b)

  coordinate-point : (n : ℕ) → coordinates n b₀
  coordinate-point zero = refl
  coordinate-point (suc n) = J.inl (coordinate-point n)

  HP : ℕ → Type ℓ
  HP n = Σ B (coordinates n)

  HP∙ : ℕ → Pointed ℓ
  HP∙ n = HP n , b₀ , coordinate-point n

  inclusion : (n : ℕ) → HP n → HP (suc n)
  inclusion n (b , u) = b , J.inl u

  classifier : (n : ℕ) → HP n → B
  classifier n = fst

  principal : (n : ℕ) → HP n → Type ℓ
  principal n x = b₀ ≡ classifier n x

  Total : ℕ → Type ℓ
  Total n = Σ (HP n) (principal n)

  projection : (n : ℕ) → Total n → HP n
  projection n = fst

  orbit : (n : ℕ) (x : HP n) (u : principal n x)
    → (b₀ ≡ b₀) ≃ principal n x
  orbit n x u = compPathrEquiv u

  loop-action : (n : ℕ) (x : HP n) → (b₀ ≡ b₀) → principal n x → principal n x
  loop-action n x g u = g ∙ u

  free-transitive : (n : ℕ) (x : HP n) (u v : principal n x)
    → isContr (Σ[ g ∈ b₀ ≡ b₀ ] loop-action n x g u ≡ v)
  free-transitive n x u v = orbit n x u .snd .equiv-proof v

  projection-fibre : (n : ℕ) (x : HP n)
    → fiber (projection n) x ≃ principal n x
  projection-fibre n x = Fibration.fiberEquiv (principal n) x

  private
    total-reorder : (n : ℕ) → Iso (Total n)
      (Σ[ s ∈ singl b₀ ] coordinates n (s .fst))
    total-reorder n .Iso.fun ((b , u) , p) = (b , p) , u
    total-reorder n .Iso.inv ((b , p) , u) = (b , u) , p
    total-reorder n .Iso.sec _ = refl
    total-reorder n .Iso.ret _ = refl

  total-coordinates : (n : ℕ) → Total n ≃ coordinates n b₀
  total-coordinates n = compEquiv (isoToEquiv (total-reorder n))
    (Σ-contractFst (isContrSingl b₀))

  total-coordinates-point : (n : ℕ)
    → total-coordinates n .fst ((b₀ , coordinate-point n) , refl)
      ≡ coordinate-point n
  total-coordinates-point n = transportRefl (coordinate-point n)

  HP0-contractible : isContr (HP zero)
  HP0-contractible = isContrSingl b₀

  HP0-equiv : HP zero ≃ Unit
  HP0-equiv = isContr→≃Unit HP0-contractible

  module Successor (n : ℕ) where
    module D = SigmaJoin (coordinates n) (λ b → b₀ ≡ b)

    private
      pairs-equiv : D.pairs ≃ Total n
      pairs-equiv = isoToEquiv
        (iso (λ { (b , u , p) → (b , u) , p })
             (λ { ((b , u) , p) → b , u , p })
             (λ _ → refl) (λ _ → refl))

    successor : HP (suc n) ≃ P.Pushout (projection n) (λ _ → tt)
    successor = compEquiv D.sigma-join-pushout
      (P.pushoutEquiv D.left D.right (projection n) (λ _ → tt)
        pairs-equiv (idEquiv (HP n)) HP0-equiv refl refl)

    on-inclusion : (x : HP n)
      → successor .fst (inclusion n x) ≡ P.inl x
    on-inclusion x = refl

  line-suspension : HP 1 ≃ Susp.Susp (b₀ ≡ b₀)
  line-suspension = compEquiv (Successor.successor zero)
    (compEquiv
      (P.pushoutEquiv (projection zero) (λ _ → tt) (λ _ → tt) (λ _ → tt)
        (total-coordinates zero) HP0-equiv (idEquiv Unit) refl refl)
      P.PushoutSusp≃Susp)

  coordinate-sequence : B → Sequence ℓ
  Sequence.obj (coordinate-sequence b) n = coordinates n b
  Sequence.map (coordinate-sequence b) {n = n} = J.inl

  module InfiniteDiagram = SigmaSequence coordinate-sequence

  HP∞ : Type ℓ
  HP∞ = S.SeqColim InfiniteDiagram.TotalSequence

  into-infinity : (n : ℕ) → HP n → HP∞
  into-infinity n = S.incl {n = n}

  into-infinity-inclusion : (n : ℕ) (x : HP n)
    → into-infinity n x ≡ into-infinity (suc n) (inclusion n x)
  into-infinity-inclusion n x = S.push {n = n} x

  module Infinite (connected : isConnected 2 B) where

    private
      collapse-with-path : (b : B) (p : b₀ ≡ b)
        → isContr (S.SeqColim (coordinate-sequence b))
      collapse-with-path b p = N.null-colimit-contractible
        where
        module N = NullTransitions (coordinate-sequence b) p
          (λ n → J.inr p , λ u → sym (J.push u p))

      collapse-coordinates : (b : B)
        → isContr (S.SeqColim (coordinate-sequence b))
      collapse-coordinates b = Trunc.rec isPropIsContr
        (collapse-with-path b) (isConnectedPath 1 connected b₀ b .fst)

    infinity-equiv : HP∞ ≃ B
    infinity-equiv = compEquiv InfiniteDiagram.colimit-sigma
      (Σ-contractSnd collapse-coordinates)

    at-stage : (n : ℕ) (x : HP n)
      → infinity-equiv .fst (into-infinity n x) ≡ classifier n x
    at-stage n x = refl

    infinity-pointed : (HP∞ , into-infinity zero (b₀ , refl)) ≃∙ (B , b₀)
    infinity-pointed = infinity-equiv , refl
