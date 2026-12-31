{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixthRimProjection where

-- The projected rim has a James invariant which hits twice
-- the identity. Precomposing with suspensions gives both
-- an upper bound on the kernel and a splitting up to two.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.HLevels using (isOfHLevelRetractFromIso)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos; ℤ)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.EtaPre using (module With)
open import StemSeven.JamesStage using (module Six)
open import HopfKernel.AttachmentKernel using (post-surjective)
import LoopHopf
open IsGroupHom
module L = LoopHopf.Between (S₊∙ 5) (S₊∙ 10)
module M = Six

module Column (n : ℕ) where
  A = π'Gr (suc n) (S₊∙ 6)
  B = π'Gr (suc n) (S₊∙ 11)
  E = suspMapπ'Hom {A = S₊∙ 10} n
  j = M.Q.A→B (suc n)
  r = π'∘∙Hom (suc n) M.rim
  p = M.Q.fib→A (suc n)
  w = compGroupHom r p

  abstract
    vanishes : (b : fst B) → isInKer j (fst w b)
    vanishes b = M.Q.Im-fib→A⊂Ker-A→B (suc n) _ T.∣ fst r b , refl ∣₁

module D = Column 9
one : fst D.B
one = S.∣ idfun∙ (S₊∙ 11) ∣₂

abstract
  bottom : isContr (π' 12 (S₊∙ 7)) → isSurjective D.w
  bottom c x = T.rec T.squash₁ (λ { (v , t) → T.map
    (λ { (a , p) → a , cong (fst D.p) p ∙ t })
    (post-surjective 10 M.rim (isConnectedFunSubtr 12 4 _ M.rim-connected) v) })
    (M.Q.Ker-A→B⊂Im-fib→A 10 x (isContr→isProp
      (isOfHLevelRetractFromIso 0 (equivToIso (fst (M.InDegree.equiv 10 (5 , refl)))) c) _ _))

module On (h : L.James) (c : isContr (π' 12 (S₊∙ 7)))
    (hit : isInIm (L.H h 9) (pos 2 ℤ[ D.B ]· one)) (n : ℕ) where
  open Column n
  H = L.H h n
  p₂ = compGroupHom w H

  private
    module At (f : S₊∙ (suc n) →∙ S₊∙ 10) where
      module P = With f
      g = P.At.by (S₊∙ 11)
      v = S.∣ suspMap n f ∣₂

      abstract
        unit : fst g one ≡ v
        unit = cong S.∣_∣₂ (∘∙-idˡ _)

        twice : (x : fst D.B) → fst (L.H h 9) (fst D.w x) ≡ pos 2 ℤ[ D.B ]· one →
          fst p₂ (fst g x) ≡ pos 2 ℤ[ B ]· v
        twice x e = cong (fst H) (cong (fst p) (P.commute M.rim x)
          ∙ P.commute (fst , refl) (fst D.r x))
          ∙ L.Right.natural n 9 f h (fst D.w x)
          ∙ cong (fst g) e ∙ homPresℤ· g one (pos 2)
          ∙ cong (pos 2 ℤ[ B ]·_) unit

        result : T.∥ Σ[ m ∈ ℤ ] fst p₂ (m ℤ[ B ]· v) ≡ pos 2 ℤ[ B ]· v ∥₁
        result = T.rec T.squash₁ (λ { (y , t) → T.map (λ { (x , q) →
          let m , e = πₙ'Sⁿ-gen-by-idfun 10 x
          in m , cong (fst p₂) (cong (m ℤ[ B ]·_) (sym unit)
            ∙ sym (homPresℤ· g one m) ∙ sym (cong (fst g) e))
            ∙ twice x (cong (fst (L.H h 9)) q ∙ t) }) (bottom c y) }) hit

  abstract
    scalar : (v : fst B) → isInIm E v →
      T.∥ Σ[ m ∈ ℤ ] fst p₂ (m ℤ[ B ]· v) ≡ pos 2 ℤ[ B ]· v ∥₁
    scalar v = T.rec T.squash₁ (λ { (z , p) → subst Result p (use z) })
      where
      Result : fst B → Type₀
      Result b = T.∥ Σ[ m ∈ ℤ ] fst p₂ (m ℤ[ B ]· b) ≡ pos 2 ℤ[ B ]· b ∥₁
      use : (z : π' (suc n) (S₊∙ 10)) → Result (fst E z)
      use = S.elim (λ _ → isProp→isSet T.squash₁) At.result

    kernel : (v : fst B) → isInIm E v → isInKer p₂ v →
      pos 2 ℤ[ B ]· v ≡ 1π' (suc (suc n))
    kernel v t e = T.rec (S.squash₂ _ _) (λ { (m , q) → sym q
      ∙ homPresℤ· p₂ v m ∙ cong (m ℤ[ B ]·_) e ∙ rUnitℤ· B m }) (scalar v t)

    image : (v : fst B) → isInIm E v → isInIm p₂ (pos 2 ℤ[ B ]· v)
    image v t = T.map (λ { (m , q) → (m ℤ[ B ]· v) , q }) (scalar v t)
