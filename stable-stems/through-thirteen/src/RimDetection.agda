{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimDetection where

-- Evaluate the desuspended square in J₂(S⁴): only the cap
-- contributes, and the collapse reads the suspended cube of η.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; Susp; Susp∙; suspFun; suspFun∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂; ∥_∥₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Relation.Nullary using (¬_)
open import SuspendedClasses using (pointed)
open import LowProducts using (η; ν)
open import Cubical.HITs.Susp using (toSusp)
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Data.Sigma using (ΣPathP)
open import StableStems.Range using (module Stem)
open import StemSeven.JamesEta using (module W₄)
import StemSeven.JamesReading as J₂
open import RimSquare
open import RimLayer
open import RimWalk
open Walk
open import TriangularCollapse using (from-set)
import ChangCorrection as Rim

private
  K = fst J₂.collapse

Ready : (a : S₊∙ 7 →∙ S₊∙ 4) → Type₀
Ready a = Σ[ w ∈ Walk {z = refl} (toSusp (S₊∙ 4) ∘ fst a)
  (fst d) (fst (η 4)) (fst r) (fst s) ] Live w

module Proof (v : Rep) where
  open At v
  module Given (left : a ∘∙ d ≡ const∙ _ _) (right : d ∘∙ r ≡ u)
    (diag : a ∘∙ η 4 ≡ W₄.w ∘∙ η 4) where

    walk : Walk {z = pt J₂.stage} (P.inr ∘ fst a) (fst d) (fst (η 4)) (fst r) (fst s)
    walk = square (cong (λ m → P.inr ∘ fst m) left) (cong fst right)
      (funExt λ y → cong P.inr (λ i → fst (diag i) y) ∙ cap (fst (η 4) y))

    private
      E = Stem.step 3 2
      abstract
        projects : (x : S₊ 10) → cong K (funExt⁻ (p walk) x) ≡
          merid (fst u x) ∙ sym (merid north)
        projects x =
          let L = sym (funExt⁻ (l walk) (fst r x))
              R = cong (P.inr ∘ fst a) (funExt⁻ (e walk) x)
              D = cong P.inr (λ i → fst (diag i) (fst s x))
              F = cap (fst u x)
          in cong (cong K) (at walk x)
            ∙ cong-∙ K L (R ∙ D ∙ F) ∙ sym (lUnit _)
            ∙ cong-∙ K R (D ∙ F) ∙ sym (lUnit _)
            ∙ cong-∙ K D F ∙ sym (lUnit _) ∙ cap-projection (fst u x)

    abstract
      top : ∣ J₂.collapse ∘∙ value walk ∣₂ ≡ ∣ suspMap 9 u ∣₂
      top = pointed (isConnectedSubtr 3 6 (sphereConnected 8)) _ _ (funExt λ
        { north → refl ; south → refl ; (merid x i) k → projects x k i })

      detected : ¬ (∣ J₂.collapse ∘∙ value walk ∣₂ ≡ 1π' 11)
      detected zero = nonzero (sym (retEq (fst E) ∣ u ∣₂)
        ∙ cong (invEq (fst E)) (sym top ∙ zero ∙ sym (IsGroupHom.pres1 (snd E)))
        ∙ retEq (fst E) (1π' 10))
