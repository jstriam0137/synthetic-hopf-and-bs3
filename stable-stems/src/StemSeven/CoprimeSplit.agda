{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CoprimeSplit where

-- The Chinese remainder decomposition for torsion subgroups. The
-- projection onto A[p] is multiplication by i · m, where i inverts
-- m modulo p. No finiteness assumption on A is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToIsEquiv)
open import Cubical.Data.Nat using (ℕ; _·_; ·-comm)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×; ≃-×)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory)
open import StemThree.TwoPrimaryReadout using (multiply)
import StemSeven.TorsionTransfer as TT

open IsGroupHom

product : {A B C D : Group₀} → GroupEquiv A C → GroupEquiv B D →
  GroupEquiv (DirProd A B) (DirProd C D)
fst (product f g) = ≃-× (fst f) (fst g)
snd (product f g) = makeIsGroupHom (λ x y →
  ≡-× (pres· (snd f) (fst x) (fst y)) (pres· (snd g) (snd x) (snd y)))

module On (A : Group₀) (comm : TT.Comm A) where
  module L = TT.Torsion A comm
  private
    module H = GroupStr (snd A)
    module U = AbGroupTheory (Group→AbGroup A comm)
    act : ℕ → fst A → fst A
    act n x = pos n ℤ[ A ]· x

  full : (n : ℕ) → ((x : fst A) → act n x ≡ H.1g) → GroupEquiv (L.group n) A
  full n p = (fst , isoToIsEquiv (iso fst (λ x → x , p x) (λ _ → refl)
    (λ _ → kerGroup≡ (L.scale n) refl))) , makeIsGroupHom (λ _ _ → refl)

  module Split (p m : ℕ) (u : TT.Inverse p m) where
    private
      i = fst u
      b = p · m
      Pair = DirProd (L.group p) (L.group m)

    projector : GroupHom A A
    projector = compGroupHom (L.scale m) (L.scale i)

    private
      P = fst projector

    abstract
      fixed : (x : fst A) → act p x ≡ H.1g → P x ≡ x
      fixed x e = snd u A x e

      killed : (x : fst A) → act m x ≡ H.1g → P x ≡ H.1g
      killed x e = cong (act i) e ∙ rUnitℤ· A (pos i)

      lands : (x : fst A) → act b x ≡ H.1g → act p (P x) ≡ H.1g
      lands x e = sym (homPresℤ· (L.scale i) (act m x) (pos p))
        ∙ cong (act i) (sym (multiply A x p m) ∙ e) ∙ rUnitℤ· A (pos i)

      idempotent : (x : fst A) → act b x ≡ H.1g → P (P x) ≡ P x
      idempotent x e = fixed (P x) (lands x e)

      complement : (x : fst A) → act b x ≡ H.1g → act m (H.inv (P x) H.· x) ≡ H.1g
      complement x e = pres· (snd (L.scale m)) _ _
        ∙ cong (H._· act m x) (presinv (snd (L.scale m)) (P x)
          ∙ cong H.inv (sym (homPresℤ· projector x (pos m))
            ∙ fixed (act m x) (sym (multiply A x p m) ∙ e)))
        ∙ H.·InvL _

    private
      encode : fst Pair → fst (L.group b)
      fst (encode ((x , _) , (y , _))) = x H.· y
      snd (encode ((x , e) , (y , f))) = pres· (snd (L.scale b)) x y
        ∙ cong₂ H._·_ (cong (λ k → act k x) (·-comm p m) ∙ multiply A x m p
          ∙ cong (act m) e ∙ rUnitℤ· A (pos m)) (multiply A y p m
          ∙ cong (act p) f ∙ rUnitℤ· A (pos p)) ∙ H.·IdL H.1g

      decode : fst (L.group b) → fst Pair
      decode (x , e) = (P x , lands x e) , (H.inv (P x) H.· x , complement x e)

      abstract
        sec : (x : fst (L.group b)) → encode (decode x) ≡ x
        sec (x , e) = kerGroup≡ (L.scale b)
          (H.·Assoc _ _ _ ∙ cong (H._· x) (H.·InvR (P x)) ∙ H.·IdL x)

        ret : (z : fst Pair) → decode (encode z) ≡ z
        ret ((x , e) , (y , f)) = ≡-× (kerGroup≡ (L.scale p) path)
          (kerGroup≡ (L.scale m) (cong (λ t → H.inv t H.· (x H.· y)) path
            ∙ H.·Assoc _ _ _ ∙ cong (H._· y) (H.·InvL x) ∙ H.·IdL y))
          where
          path : P (x H.· y) ≡ x
          path = pres· (snd projector) x y ∙ cong₂ H._·_ (fixed x e) (killed y f) ∙ H.·IdR x

    equivalence : GroupEquiv (DirProd (L.group p) (L.group m)) (L.group (p · m))
    equivalence = (encode , isoToIsEquiv (iso encode decode sec ret))
      , makeIsGroupHom (λ { ((x , _) , (y , _)) ((z , _) , (t , _)) →
        kerGroup≡ (L.scale b) (U.comm-4 x z y t) })
