{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module LongAxisCover where

-- A complementary bit contributes no new image when its value is
-- either zero or a specified multiple of the long generator.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Data.Fin.Base using (Fin; fone; fzero)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×; _×_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (ImageBound; image-via; source-bound)
open import StemThree.BoundTransfers using (fin-bound)
open import ThreeByThree using (send; Period)
open IsGroupHom

module At (n k : ℕ) {Y G : Group₀} (w : GroupHom Y G)
  (chart : GroupEquiv (DirProd (ℤGroup/ (suc (suc n))) (ℤGroup/ 2)) Y)
  (first : fst Y) (mark : fst (fst chart) (fone , fzero) ≡ first)
  (short : (x : fst Y) → Period 2 Y x →
    T.∥ isInKer w x ⊎ (fst w x ≡ pos k ℤ[ G ]· fst w first) ∥₁) where
  private
    C = ℤGroup/ (suc (suc n))
    axis = pos k ℤ[ G ]· fst w first
    module A = GroupStr (snd G)
    B = ℤGroup/ 2
    module X = GroupStr (snd C)
    e = GroupEquiv→GroupHom chart
    push = compGroupHom e w
    line : GroupHom C G
    line = compGroupHom ((λ a → a , fzero) ,
      makeIsGroupHom (λ _ _ → ≡-× refl (sym (GroupStr.·IdR (snd B) fzero)))) push

    abstract
      eighth : fst line (pos k ℤ[ C ]· fone) ≡ axis
      eighth = homPresℤ· line fone (pos k)
        ∙ cong (pos k ℤ[ G ]·_) (cong (fst w) mark)

  private
    abstract
      second : (b : Fin 2) → isInIm line (fst push (fzero , b))
      second b = T.map (Sum.rec (λ p → fzero , pres1 (snd line) ∙ sym p)
        (λ p → pos k ℤ[ C ]· fone , eighth ∙ sym p))
        (short _ (send {n = 2} e (fzero , b) (≡-× (rUnitℤ· C (pos 2)) (Chart.period 1 B idGroupEquiv b))))

      cover : (x : fst Y) → isInIm line (fst w x)
      cover x = subst (λ u → isInIm line (fst w u)) (secEq (fst chart) x)
        (pair (invEq (fst chart) x))
        where
        pair : (z : Fin (suc (suc n)) × Fin 2) → isInIm line (fst push z)
        pair (a , b) = T.map (λ { (z , p) → a X.· z , pres· (snd line) a z
          ∙ cong (fst line a A.·_) p ∙ sym (pres· (snd push) (a , fzero) (fzero , b))
          ∙ cong (fst push) (≡-× (X.·IdR a) (GroupStr.·IdL (snd B) b)) }) (second b)

  axis-map : GroupHom C G
  axis-map = line

  abstract
    covers : (x : fst Y) → isInIm axis-map (fst w x)
    covers = cover

    bound : ImageBound (suc (suc n)) (fst w)
    bound = image-via (fst w) (fst line) cover (source-bound (fst line) (fin-bound (suc (suc n))))
