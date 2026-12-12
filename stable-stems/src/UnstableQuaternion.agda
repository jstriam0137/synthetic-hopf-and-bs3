{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableQuaternion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP; ≡-×)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory)
open import HopfStable.Connectivity using (connected-pi'-contractible)
import StemSeven.JamesFibre as F
import StemSeven.JamesCoordinates as J

-- In all degrees k ≥ 2 the sum of postcomposition by q and suspension
-- gives πₖ(S⁷) × πₖ₋₁(S³) ≅ πₖ(S⁴). Only a truncated chart is needed.
module Given (q : F.Map) (s : F.Chart q) (n : ℕ) where
  open J.On q s n
  B = π'Gr (suc n) (S₊∙ 7)
  post = Q.A→B (suc n)
  private
    module U = GroupStr (snd A)
    module V = GroupStr (snd D)
    module W = AbGroupTheory (Group→AbGroup A (π'-comm n {A = S₊∙ 4}))
    e = F.On.chart q s
    change = fst (π'Iso (suc n) e)
    proj : Q.fib →∙ S₊∙ 7
    proj = fst , refl
    incl = Q.fib→A (suc n)
    open IsGroupHom

    -- Postcomposition is monic: the fibre inclusion is null since its
    -- source is a three-sphere and π₃(S⁷) is trivial.
    abstract
      small : isContr (π' 3 (S₊∙ 7))
      small = connected-pi'-contractible {A = S₊∙ 7} 2 (isConnectedSubtr 5 3 (sphereConnected 7))

      on-sphere : (u : π' (suc (suc n)) (S₊∙ 3)) → isInKer incl (fst change u)
      on-sphere = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ST.∣_∣₂ (sym (∘∙-assoc proj (≃∙map e) f))
        ∙ cong (ST.map (_∘∙ f)) (isContr→isProp small ST.∣ proj ∘∙ ≃∙map e ∣₂ (1π' 3))
        ∙ cong ST.∣_∣₂ (ΣPathP (refl , sym (rUnit refl)))

      null : (x : π' (suc (suc n)) Q.fib) → isInKer incl x
      null x = cong (fst incl) (sym (secEq change x)) ∙ on-sphere (invEq change x)

      mono : isInjective post
      mono x p = T.rec (ST.squash₂ _ _) (λ { (u , r) → sym r ∙ null u })
        (Q.Ker-A→B⊂Im-fib→A (suc n) x p)

  assemble : GroupHom (DirProd B D₃) A
  fst assemble (b , d) = fst post b U.· fst E d
  snd assemble = makeIsGroupHom λ { (b , d) (c , h) →
    cong₂ U._·_ (pres· (snd post) b c) (pres· (snd E) d h)
    ∙ W.comm-4 (fst post b) (fst post c) (fst E d) (fst E h) }

  private
    abstract
      -- Apply the boundary to see that the suspended component is zero.
      -- Then the first component is zero by monicity of postcomposition.
      unique : isInjective assemble
      unique (b , d) p = ≡-× (mono b b-zero) d-zero
        where
        d-zero : d ≡ 1π' (suc n)
        d-zero = injective d
          (sym (V.·IdL _) ∙ cong (V._· fst ∂ (fst E d))
            (sym (Q.Im-A→B⊂Ker-B→fib n _ T.∣ b , refl ∣₁))
           ∙ sym (pres· (snd ∂) _ _) ∙ cong (fst ∂) p ∙ pres1 (snd ∂))
        b-zero : isInKer post b
        b-zero = sym (U.·IdR _) ∙ cong (fst post b U.·_)
          (sym (cong (fst E) d-zero ∙ pres1 (snd E))) ∙ p

      -- Lift the difference from the suspended coordinate using exactness.
      onto : isSurjective assemble
      onto a = T.map (λ { (b , r) → (b , d) , cong (U._· z) r
        ∙ sym (U.·Assoc _ _ _) ∙ cong (a U.·_) (U.·InvL z) ∙ U.·IdR a })
        (Q.Ker-B→fib⊂Im-A→B n diff in-kernel)
        where
        d : fst D₃
        d = fst (representative a)
        z : fst A
        z = fst E d
        diff : fst A
        diff = a U.· U.inv z
        in-kernel : isInKer ∂ diff
        in-kernel = pres· (snd ∂) a _ ∙ cong (fst ∂ a V.·_)
          (presinv (snd ∂) z ∙ cong V.inv (snd (representative a))) ∙ V.·InvR _

    bijection : BijectionIso (DirProd B D₃) A
    BijectionIso.fun bijection = assemble
    BijectionIso.inj bijection = unique
    BijectionIso.surj bijection = onto

  splitting : GroupEquiv (DirProd B D₃) A
  splitting = BijectionIsoToGroupEquiv bijection

  formula : (b : fst B) (d : fst D₃) →
    fst (fst splitting) (b , d) ≡ fst post b U.· fst E d
  formula b d = refl
