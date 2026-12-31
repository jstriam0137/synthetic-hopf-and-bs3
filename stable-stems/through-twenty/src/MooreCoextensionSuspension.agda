{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MooreCoextensionSuspension where

-- In any degree in which suspension is injective, every class
-- of period k coextends over the degree-k Moore space. The
-- target sphere need not be in the stable range.
open import Cubical.Foundations.Prelude hiding (Lift; lift)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import LowMoore using (module Space)
open import HopfLiftDesuspension using (suspend-composite-at)
import StemSeven.EtaPre as Pre
import Toda
open S using (∣_∣₂)
open IsGroupHom

module At (m n k : ℕ) (g : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
  module M = Space n k
  private module Co = Toda.Triple (idfun∙ _) M.degree g
  G = π'Gr m M.S
  E = suspMapπ'Hom {A = M.S} m
  Lift = Σ[ v ∈ (S₊∙ (suc (suc m)) →∙ M.M) ] M.top ∘∙ v ≡ suspMap m g

  private
    D = π'Gr n M.S
    A = π'Gr (suc m) (S₊∙ (suc (suc n)))
    unit = ∣ idfun∙ M.S ∣₂
    rise = suspMapπ'Hom {A = M.S} n
    by = Pre.With.At.by g (S₊∙ (suc (suc n)))
    pre : fst D → fst G
    pre = S.map (_∘∙ g)

    abstract
      natural : (t : fst D) → fst E (pre t) ≡ fst by (fst rise t)
      natural = S.elim (λ _ → S.isSetPathImplicit) λ u → cong ∣_∣₂ (suspend-composite-at n m u g)

      top : M.top ≡ Co.projection
      top = ΣPathP (funExt (λ { (P.inl _) → refl ; (P.inr x) → refl ; (P.push x i) → refl }) , refl)

  abstract
    lift : ∣ M.degree ∘∙ g ∣₂ ≡ 1π' (suc m) → T.∥ Lift ∥₁
    lift z = T.map (λ q → Co.coextension q , cong (_∘∙ Co.coextension q) top ∙ Co.lift q)
      (Iso.fun S.PathIdTrunc₀Iso z)

    exists : isInjective E → pos k ℤ[ G ]· ∣ g ∣₂ ≡ 1π' (suc m) → T.∥ Lift ∥₁
    exists mono t = lift (mono _ (cong (fst E) (cong pre M.mark) ∙ natural _
      ∙ cong (fst by) (homPresℤ· rise unit (pos k)) ∙ homPresℤ· by _ (pos k)
      ∙ cong (pos k ℤ[ A ]·_) (sym (natural unit))
      ∙ sym (homPresℤ· E (pre unit) (pos k))
      ∙ cong (fst E) (cong (pos k ℤ[ G ]·_) (cong ∣_∣₂ (∘∙-idʳ g)) ∙ t) ∙ pres1 (snd E)))
