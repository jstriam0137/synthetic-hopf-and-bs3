{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module DoubleUnit where

-- Under the additive suspension adjunction the map induced by
-- the double unit is precisely the double suspension, in every degree.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙; toSuspPointed; toSusp; fromSusp→toΩ)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; bot□; botᵣIso)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupHom; compGroupIso; GroupIso→GroupEquiv; invGroupIso; GroupIso→GroupHom)
open import MultipleLift using (Divides; module By)
import AdditiveAdjunction

module On (X : Pointed₀) where
  S = Susp∙ (typ X)
  R = Susp∙ (typ S)
  j : X →∙ Ω (Ω R)
  j = Ω→ (toSuspPointed S) ∘∙ toSuspPointed X
  private
    one : {A : Pointed₀} (k : ℕ) (g : S₊∙ (suc k) →∙ A) →
      fromSusp→toΩ (suspMap k g) ≡ toSuspPointed A ∘∙ g
    one {A} k g = cong fromSusp→toΩ (bot□ {A = A} k g)
      ∙ Iso.ret (botᵣIso {A = A} (suc k)) _

  module At (r : ℕ) where
    module P = AdditiveAdjunction.On.At R (suc r)
    module Q = AdditiveAdjunction.On.At (Ω R) r
    e = compGroupIso P.adj Q.adj
    u = invGroupIso e
    h = GroupIso→GroupHom u
    a = π'∘∙Hom r j
    E = compGroupHom (suspMapπ'Hom {A = X} r) (suspMapπ'Hom {A = S} (suc r))
    private
      twice : (g : S₊∙ (suc r) →∙ X) → Q.down (P.down (suspMap (suc r) (suspMap r g))) ≡ j ∘∙ g
      twice g = cong Q.down (one (suc r) (suspMap r g))
        ∙ →∙Homogeneous≡ (isHomogeneousPath _ _)
          (funExt λ x → Ω→∘ (toSuspPointed S) (suspMap r g) (toSusp (S₊∙ (suc r)) x)
            ∙ cong (fst (Ω→ (toSuspPointed S))) (cong (λ f → fst f x) (one r g)))

    abstract
      down : (x : fst (π'Gr r X)) → Iso.fun (fst e) (fst E x) ≡ fst a x
      down = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ST.∣_∣₂ (twice g)

      death : (x : fst (π'Gr r X)) → isInKer E x → isInKer a x
      death x p = sym (down x) ∙ cong (Iso.fun (fst e)) p ∙ IsGroupHom.pres1 (snd e)

      transfer : (m : ℕ) → Divides m a → Divides m E
      transfer m test = By.identify m (compGroupHom a h) E
        (λ x → cong (fst h) (sym (down x)) ∙ Iso.ret (fst e) _)
        (By.compose m a h test (By.equivalence m (GroupIso→GroupEquiv u)))
