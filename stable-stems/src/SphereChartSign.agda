{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SphereChartSign where
open import Cubical.Foundations.Prelude hiding (lift)
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Bool.Base using (Bool; true; false)
open import Cubical.Data.Int.Base using (pos; -_)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.HITs.Sn
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr')
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ≅ℤ-idfun∙)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (groupEquivPresGen)

act : (n : ℕ) → Bool → S₊ n → S₊ n
act n false = idfun _
act n true = invSphere

module On (n : ℕ) where
  private
    d = suc (suc n)
    X = S₊∙ d
    G = π'Gr (suc n) X
    module G = GroupStr (snd G)
    basis = GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ (suc n))
    degree = fst (fst basis)
    unit = ST.∣ idfun∙ X ∣₂
    negative : fst (-Π (idfun∙ X)) ≡ invSphere
    negative = funExt (λ { north → invSphere'≡ north ; south → invSphere'≡ south
                         ; (merid a i) → invSphere'≡ (merid a i) })
    module Mark (e : S₊ d ≃ S₊ d) (p : fst e (pt X) ≡ pt X) where
      move : GroupEquiv G G
      move = π'Iso (suc n) (e , p)
      a = fst (fst move) unit
      underlying : fst ((fst e , p) ∘∙ idfun∙ X) ≡ fst e
      underlying = refl
      abstract
        sig : T.∥ Σ[ b ∈ Bool ] (fst e ≡ act d b) ∥₁
        sig = choose (groupEquivPresGen G basis unit (inl (πₙ'Sⁿ≅ℤ-idfun∙ (suc n)))
          (compGroupEquiv move basis))
          where
          lift : {u v : fst G} → degree u ≡ degree v → u ≡ v
          lift {u} {v} q = sym (retEq (fst basis) u) ∙ cong (invEq (fst basis)) q ∙ retEq (fst basis) v
          choose : (degree a ≡ pos 1) ⊎ (degree a ≡ - pos 1) →
            T.∥ Σ[ b ∈ Bool ] (fst e ≡ act d b) ∥₁
          choose (inl q) = T.map (λ h → false , (sym underlying ∙ cong fst h))
            (Iso.fun (ST.PathIdTrunc₀Iso {a = (fst e , p) ∘∙ idfun∙ X} {b = idfun∙ X})
              (lift (q ∙ sym (πₙ'Sⁿ≅ℤ-idfun∙ (suc n)))))
          choose (inr q) = T.map (λ h → true , (sym underlying ∙ cong fst h ∙ negative))
            (Iso.fun (ST.PathIdTrunc₀Iso {a = (fst e , p) ∘∙ idfun∙ X} {b = -Π (idfun∙ X)})
              (lift (q ∙ cong -_ (sym (πₙ'Sⁿ≅ℤ-idfun∙ (suc n)))
                ∙ sym (IsGroupHom.presinv (snd basis) unit))))
  abstract
    sign : (e : S₊ d ≃ S₊ d) → T.∥ Σ[ b ∈ Bool ] (fst e ≡ act d b) ∥₁
    sign e = Tr.rec T.squash₁ (Mark.sig e)
      (fst (isConnectedSubtr' (suc n) 1 (isConnectedPathSⁿ (suc n) (fst e (pt X)) (pt X))))
