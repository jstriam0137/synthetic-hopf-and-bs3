{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ReversedImage where

-- Recover a reversed class up to inversion and a suspension of a
-- self-map. Any subgroup closed under these operations is reflected.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous; →∙Homogeneous≡)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedFun; isConnectedSuc→isSurjection)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
import TodaReversal
import SphereDual

module At (n : ℕ) {W B : Pointed₀}
  (v : S₊∙ (suc n) →∙ (B →∙ W ∙)) (u : B →∙ (S₊∙ (suc n) →∙ W ∙)) where
  X = S₊∙ (suc n)
  A = S₊∙ (suc (suc n))
  G = π'Gr (suc n) B
  module D = TodaReversal.Dual W using (Maps; initial; pre; pull)
  module O = TodaReversal.Exchange X X W using (Domain; Range; classes; transpose)
  open SphereDual.Pairing W using (swap)
  module H = GroupStr (snd (π'Gr (suc n) (D.Maps X)))
  module Y = GroupStr (snd G)

  image : fst G → ST.∥ O.Range ∥₂
  image x = ST.map (_∘∙ v) (ST.map D.pre x)
  evaluate : fst G → ST.∥ O.Range ∥₂
  evaluate y = O.classes (ST.map (u ∘∙_) y)

  module With (hom : isHomogeneous (D.Maps X))
    (cover : isConnectedFun 2 (fst (post∘∙ X v)))
    (detect : isConnectedFun 2 (fst (post∘∙ A u)))
    (sign : (t : O.Domain) → ∣ swap (O.transpose t) ∣₂ ≡ H.inv ∣ t ∣₂) where
    private
      post = π'∘∙Hom (suc n) u
      abstract
        natural : (f : A →∙ B) → swap (D.pre f ∘∙ swap u) ≡ u ∘∙ f
        natural f = →∙Homogeneous≡ hom (funExt λ a → ΣPathP (refl ,
          cong-∙ (λ m → fst m a) (cong (D.pull f) (snd (swap u))) (D.initial f)
          ∙ sym (rUnit (snd (fst u (fst f a))))))

    module Along (h : X →∙ X) (p : v ∘∙ h ≡ swap u) where
      s = suspFun∙ (fst h)
      adjust : fst G → fst G
      adjust y = Y.inv (ST.map (_∘∙ s) y)
      private
        module R = TodaReversal.Restrict {A = X} {W = W} h using (natural)
        read = ST.map (λ (z : O.Range) → swap (z ∘∙ h))
        abstract
          first : (x : fst G) → read (image x) ≡ fst post x
          first = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
            cong ∣_∣₂ (cong swap (∘∙-assoc (D.pre f) v h ∙ cong (D.pre f ∘∙_) p) ∙ natural f)

          second : (y : fst G) → read (evaluate y) ≡ fst post (adjust y)
          second = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
            cong (λ z → ∣ swap z ∣₂) (sym (R.natural (u ∘∙ g)))
            ∙ sign ((u ∘∙ g) ∘∙ s)
            ∙ cong H.inv (cong ∣_∣₂ (∘∙-assoc u g s))
            ∙ sym (IsGroupHom.presinv (snd post) ∣ g ∘∙ s ∣₂)

      abstract
        compare : (x y : fst G) → image x ≡ evaluate y → x ≡ adjust y
        compare x y e = SphereDual.faithful (u ∘∙_) detect x (adjust y)
          (sym (first x) ∙ cong read e ∙ second y)

    abstract
      reflect : (P : fst G → Type₀) → ((x : fst G) → isProp (P x)) →
        ((h : X →∙ X) (x : fst G) → P x → P (ST.map (_∘∙ suspFun∙ (fst h)) x)) →
        ((x : fst G) → P x → P (Y.inv x)) →
        (x y : fst G) → image x ≡ evaluate y → P y → P x
      reflect P prop pre inv x y e py = T.rec (prop x)
        (λ { (h , p) → subst P (sym (Along.compare h p x y e)) (inv _ (pre h y py)) })
        (isConnectedSuc→isSurjection cover (swap u))
