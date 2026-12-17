{-# OPTIONS --safe --cubical --guardedness #-}
module RelativeThree where

-- An element which reads to zero over 3a reduces all coordinates
-- over multiples of a to the three residues, with no choice of a
-- section and no prior bound on the kernel of the projection.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Fin.Base using (Fin; fsuc; fzero)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer; IsGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.FiniteFamilyBound using (ImageBound)

module At {F H K : Group₀} (q : GroupHom F H) (h : GroupHom F K) (a : fst H) where
  private
    open IsGroupHom
    module X = GroupStr (snd F)
    module Y = GroupStr (snd H)
    module Z = GroupStr (snd K)

  power : ℕ → fst H
  power n = pos n ℤ[ H ]· a

  Residue = Σ[ i ∈ Fin 3 ] Σ[ v ∈ fst F ] fst q v ≡ power (fst i)

  value : Residue → fst K
  value r = fst h (fst (snd r))

  module Relation (r : fst F) (over : fst q r ≡ power 3) (null : isInKer h r) where
    private
      sub : fst F → fst F
      sub v = X.inv r X.· v

      abstract
        same : (v : fst F) → fst h (sub v) ≡ fst h v
        same v = pres· (snd h) _ _ ∙ cong (Z._· fst h v)
          (presinv (snd h) r ∙ cong Z.inv null ∙ GroupTheory.inv1g K) ∙ Z.·IdL _

        step : (n : ℕ) (v : fst F) → fst q v ≡ power (suc (suc (suc n))) →
          fst q (sub v) ≡ power n
        step n v p = pres· (snd q) _ _ ∙ cong₂ Y._·_
          (presinv (snd q) r ∙ cong Y.inv over) (p ∙ decompose)
          ∙ Y.·Assoc _ _ _ ∙ cong (Y._· power n) (Y.·InvL _) ∙ Y.·IdL _
          where
          decompose : power (suc (suc (suc n))) ≡ power 3 Y.· power n
          decompose = cong (a Y.·_) (cong (a Y.·_) (cong (a Y.·_) (sym (Y.·IdL _))
            ∙ Y.·Assoc _ _ _) ∙ Y.·Assoc _ _ _) ∙ Y.·Assoc _ _ _

    abstract
      reduce : (n : ℕ) (v : fst F) → fst q v ≡ power n → Σ[ w ∈ Residue ] value w ≡ fst h v
      reduce zero v p = (fzero , v , p) , refl
      reduce (suc zero) v p = (fsuc fzero , v , p) , refl
      reduce (suc (suc zero)) v p = (fsuc (fsuc fzero) , v , p) , refl
      reduce (suc (suc (suc n))) v p =
        let w , e = reduce n (sub v) (step n v p)
        in w , e ∙ same v

  abstract
    bound : ((v : fst F) → isInKer q v → isInKer h v) → ImageBound 3 value
    bound kernel l f = PT.∣ (λ i → fst (f i)) , (λ i j p → agree (f i) (f j) p) ∣₁
      where
      agree : (v w : Residue) → fst v ≡ fst w → value v ≡ value w
      agree (i , v , p) (j , w , t) eq = GroupTheory.·CancelR K (Z.inv (fst h w))
        (sym (pres· (snd h) v (X.inv w) ∙ cong (fst h v Z.·_) (presinv (snd h) w))
        ∙ kernel (v X.· X.inv w) (pres· (snd q) v _ ∙ cong (fst q v Y.·_)
          (presinv (snd q) w ∙ cong Y.inv (t ∙ cong (λ k → power (fst k)) (sym eq) ∙ sym p)) ∙ Y.·InvR _)
        ∙ sym (Z.·InvR _))
