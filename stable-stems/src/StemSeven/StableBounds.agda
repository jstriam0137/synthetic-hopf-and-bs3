{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.StableBounds where

-- Bounds on the next kernels suffice. They rule out any further
-- growth up to the two exponents appearing in the stable splitting.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Sigma using (_×_; ≡-×)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import StemThree.FiniteFamilyBound using (Bound; pair-label; pair-label-injective)
open import StemThree.BoundTransfers using (fin-bound; group-equiv-bound)
open import StemSeven.Projection using (G)
open import StemSeven.Stable using (K; bridge)
import StemSeven.TorsionTransfer as TT
import StemSeven.TorsionBridge as B
import StemSeven.SmallKernel as Small

pair : {A D : Type₀} {m n : ℕ} → Bound m A → Bound n D → Bound (m · n) (A × D)
pair a d l f = T.rec2 T.squash₁ (λ { (u , e) (v , r) →
  T.∣ (λ i → pair-label (u i , v i)) ,
    (λ i j p → ≡-× (e i j (cong fst (pair-label-injective p)))
      (r i j (cong snd (pair-label-injective p)))) ∣₁ }) (a l (fst ∘ f)) (d l (snd ∘ f))

module Along (G' K' : Group₀) (comm : TT.Comm G') (e : GroupEquiv G' K') where
  open B.Along G' K' comm e using (module Stable; module At)
  private
    module H = Small.On G' comm

  abstract
    binary : Bound 16 (fst (Stable.group 32)) → Bound 16 (fst (Stable.group 16384))
    binary b = group-equiv-bound (At.equivalence 16384)
      (H.binary (group-equiv-bound (invGroupEquiv (At.equivalence 32)) b))

    ternary : Bound 3 (fst (Stable.group 9)) → Bound 3 (fst (Stable.group 27))
    ternary b = group-equiv-bound (At.equivalence 27)
      (H.ternary (group-equiv-bound (invGroupEquiv (At.equivalence 9)) b))

    stable-size : GroupEquiv
      (DirProd (ℤGroup/ 5) (DirProd (Stable.group 27) (Stable.group 16384))) K' →
      Bound 16 (fst (Stable.group 32)) → Bound 3 (fst (Stable.group 9)) → Bound 240 (fst K')
    stable-size split b t = group-equiv-bound split
      (pair (fin-bound 5) (pair (ternary t) (binary b)))

    size : GroupEquiv
      (DirProd (ℤGroup/ 5) (DirProd (Stable.group 27) (Stable.group 16384))) K' →
      Bound 16 (fst (Stable.group 32)) → Bound 3 (fst (Stable.group 9)) → Bound 240 (fst G')
    size split b t = group-equiv-bound (invGroupEquiv e) (stable-size split b t)

open Along G K (π'-comm 14 {A = S₊∙ 9}) bridge public using (binary; ternary; stable-size; size)
