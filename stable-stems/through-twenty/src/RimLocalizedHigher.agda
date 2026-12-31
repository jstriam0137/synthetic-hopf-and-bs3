{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module RimLocalizedHigher where

-- The degree-23 gap for the relative James fibre gives one more
-- multiplication square. Boundedness is only needed on the product
-- model to obtain the subsequent covers modulo three.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.HITs.PropositionalTruncation as T

private module NextCohomologyEmbedding where
  -- A comparison in degree n gives an embedding one degree higher
  -- when all degree-(n+1) classes on the target vanish. Components
  -- reduce to vanishing, loops to the original comparison.
  open import Cubical.Foundations.Equiv
  open import Cubical.Foundations.HLevels
  open import Cubical.Foundations.Isomorphism
  open import Cubical.Foundations.Pointed using (typ)
  open import Cubical.Functions.Embedding using (isEmbedding)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1; isHomogeneousEM)
  open import Cubical.Algebra.AbGroup.Base using (AbGroup)
  open import FibreCohomology using (pull)

  module At {X Y : Type₀} (f : X → Y) (A : AbGroup ℓ-zero) (n : ℕ) where
    private
      r = pull f (EM A (suc n))
      pre : (P : Y → Type₀) → ((y : Y) → P y) → ((x : X) → P (f x))
      pre P g x = g (f x)

      abstract
        loops : isEquiv (pull f (EM A n)) → (g : Y → EM A (suc n)) →
          isEquiv (cong {x = g} {y = g} r)
        loops e g = isoToIsEquiv (compIso start (compIso middle end))
          where
          P : Y → Type₀
          P y = g y ≡ g y
          move : (λ (_ : Y) → EM A n) ≡ P
          move = funExt λ y → isoToPath (Iso-EM-ΩEM+1 {G = A} n)
            ∙ cong (λ Z → typ (Ω Z)) (isHomogeneousEM {G = A} (suc n) (g y))
          start : Iso (g ≡ g) ((y : Y) → P y)
          start = iso funExt⁻ funExt (λ _ → refl) (λ _ → refl)
          middle : Iso ((y : Y) → P y) ((x : X) → P (f x))
          middle = equivToIso (pre P , subst (λ Q → isEquiv (pre Q)) move e)
          end : Iso ((x : X) → P (f x)) (r g ≡ r g)
          end = iso funExt funExt⁻ (λ _ → refl) (λ _ → refl)

    abstract
      embedding : isEquiv (pull f (EM A n)) → isContr S.∥ (Y → EM A (suc n)) ∥₂ → isEmbedding r
      embedding e c g h = T.rec (isPropIsEquiv _) (λ p →
        subst (λ z → isEquiv (cong {x = g} {y = z} r)) p (loops e g))
        (Iso.fun S.PathIdTrunc₀Iso (isContr→isProp c S.∣ g ∣₂ S.∣ h ∣₂))

open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (homPresℤ·)
open import RelativeMultiple using (Killed)
open import MultipleLift using (Divides)
open import FibreCohomology using (fibre; down)
open import LoopDetection using (Mod)
open import TernaryCohomology using (Quiet)
open import RimProductRealization using (Model; Comparison)
import RimProductAxes as Axes
module Next = NextCohomologyEmbedding
import FibreComparisonStep as Step
import BoundedKernel
open IsGroupHom

module A = Axes.Degree 20 (3 , refl)
module B = Axes.Degree 21 (2 , refl)
module D = Axes.Degree 22 (1 , refl)

abstract
  bound₂₁ : (k : ℕ) → Killed k A.U → Killed k (π'Gr 21 (S₊∙ 11)) → Killed k A.G
  bound₂₁ k l r x = A.joint _ _
    (homPresℤ· A.left x (pos k) ∙ l _ ∙ sym (pres1 (snd A.left)))
    (homPresℤ· A.right x (pos k) ∙ r _ ∙ sym (pres1 (snd A.right)))

  bound₂₂ : (k : ℕ) → Killed k B.U → Killed k (π'Gr 22 (S₊∙ 11)) → Killed k B.G
  bound₂₂ k l r x = B.joint _ _
    (homPresℤ· B.left x (pos k) ∙ l _ ∙ sym (pres1 (snd B.left)))
    (homPresℤ· B.right x (pos k) ∙ r _ ∙ sym (pres1 (snd B.right)))

module Given {F : Pointed₀} (c : isConnected 8 (typ F)) (j : Model →∙ F)
  (cj : isConnectedFun 4 (fst j)) (test : Comparison j) (gap : Quiet (typ F) 23) where
  module Q = π'LES j

  private
    abstract
      enough : Mod 3 Q.fib 22
      enough V k = fibre (fst j) (isConnectedSubtr 3 5 c) V 22
        (Next.At.embedding (fst j) V 22 (test V k) (gap V k)) (pt F)

  module U = Step.At 3 17 j (cj (pt F)) (λ V k → down V 21 (enough V k))
  module V = Step.At 3 18 j (cj (pt F)) enough

  abstract
    square₂₁ : Divides 3 (Q.A→B 20)
    square₂₁ = U.square

    square₂₂ : Divides 3 (Q.A→B 21)
    square₂₂ = V.square

    covers₂₂ : (k : ℕ) → Killed (suc k) A.G → (x : fst U.Y) → U.Modulo x
    covers₂₂ k a = U.next (BoundedKernel.At.reflect 3 U.f U.square T.∣ k , a ∣₁)

    covers₂₃ : (k : ℕ) → Killed (suc k) B.G → (x : fst V.Y) → V.Modulo x
    covers₂₃ k a = V.next (BoundedKernel.At.reflect 3 V.f V.square T.∣ k , a ∣₁)
