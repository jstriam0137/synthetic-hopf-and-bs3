{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopHopf where

-- Transport the fibre sequence along its bottom comparison and
-- along the two suspension-loop adjunctions.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (isEquiv; invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□)
open import Cubical.Algebra.Group.Morphisms
  using (GroupEquiv; GroupHom; IsGroupHom; isInIm; isInKer; isInjective)
open import Cubical.Algebra.Group.MorphismProperties
  using (GroupEquiv→GroupHom; invGroupEquiv; compGroupHom)

open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Susp using (Susp∙; north; south; merid)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣIso)
open import SevenFibreHopf using (module Adj)
import StemSeven.EtaPre as P

module Between (X Y : Pointed₀) where
  James = Ω (Susp∙ (typ X)) →∙ Ω (Susp∙ (typ Y))
  module Source = Adj X
  module Target = Adj Y
  σ = toSuspPointed X
  open IsGroupHom

  H : James → (n : ℕ) → GroupHom (π'Gr (suc n) (Susp∙ (typ X))) (π'Gr (suc n) (Susp∙ (typ Y)))
  H h n = compGroupHom (Source.down n) (compGroupHom (π'∘∙Hom n h) (Target.up n))

  module With (h : James) (j : X →∙ π'LES.fib h)
    (triangle : (x : typ X) → fst (fst j x) ≡ fst σ x)
    (n : ℕ) where

    module F = π'LES h
    include = π'∘∙Hom n j
    project = F.fib→A n
    adj = fst (Source.adj n)
    E = suspMapπ'Hom {A = X} n

    abstract
      square : (x : fst (π'Gr n X)) → fst E x ≡ Iso.fun adj (fst project (fst include x))
      square = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ST.∣_∣₂ (bot□ {A = X} n u)
        ∙ cong (Iso.fun adj) (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
          (funExt (λ a → sym (triangle (fst u a))))))

      lower : (x : fst (π'Gr n X)) → fst project (fst include x) ≡ Iso.inv adj (fst E x)
      lower x = sym (Iso.ret adj _) ∙ cong (Iso.inv adj) (sym (square x))

    abstract
      annihilate : (x : fst (π'Gr n X)) → isInKer (H h n) (fst E x)
      annihilate x = cong (fst (Target.up n)) (F.Im-fib→A⊂Ker-A→B n _
        T.∣ fst include x , lower x ∣₁) ∙ pres1 (snd (Target.up n))

  module Degree (h : James) (j : X →∙ π'LES.fib h)
    (triangle : (x : typ X) → fst (fst j x) ≡ fst σ x)
    (n : ℕ) (e : isEquiv (fst (π'∘∙Hom n j))) where

    open With h j triangle n
    private
      chart : GroupEquiv (π'Gr n X) (π'Gr n F.fib)
      chart = (fst include , e) , snd include
      back = GroupEquiv→GroupHom (invGroupEquiv chart)

    boundary : GroupHom (π'Gr (suc (suc n)) (Susp∙ (typ Y))) (π'Gr n X)
    boundary = compGroupHom (Target.down (suc n)) (compGroupHom (F.B→fib n) back)

    abstract
      previous : (x : fst (π'Gr n X)) → isInKer E x → isInIm boundary x
      previous x p = T.map (λ { (y , r) → fst (Target.up (suc n)) y ,
        cong (fst back) (cong (fst (F.B→fib n)) (Iso.ret (fst (Target.adj (suc n))) y)
          ∙ r) ∙ retEq (fst chart) x })
        (F.Ker-fib→A⊂Im-B→fib n (fst include x)
          (lower x ∙ cong (Iso.inv adj) p ∙ pres1 (snd (Source.down n))))

      injective : isContr (π' (suc (suc (suc n))) (Susp∙ (typ Y))) → isInjective E
      injective c x p = T.rec (ST.squash₂ _ _) (λ { (z , r) → sym r
        ∙ cong (fst boundary) (isContr→isProp c z _) ∙ pres1 (snd boundary) }) (previous x p)

      exact : (x : π' (suc (suc n)) (Susp∙ (typ X))) → isInKer (H h n) x → isInIm E x
      exact x p = T.map (λ { (a , r) → fst back a , square (fst back a)
        ∙ cong (Iso.fun adj) (cong (fst project) (secEq (fst chart) a) ∙ r)
        ∙ Iso.sec adj x })
        (F.Ker-A→B⊂Im-fib→A n (Iso.inv adj x)
          (sym (Iso.ret (fst (Target.adj n)) _) ∙ cong (fst (Target.down n)) p
            ∙ pres1 (snd (Target.down n))))

      following : (x : π' (suc (suc (suc n))) (Susp∙ (typ X))) →
        isInKer boundary (fst (H h (suc n)) x)
      following x = cong (fst back) (F.Im-A→B⊂Ker-B→fib n _
        T.∣ fst (Source.down (suc n)) x , sym (Iso.ret (fst (Target.adj (suc n))) _) ∣₁)
        ∙ pres1 (snd back)

    -- Exactness at the source of the boundary, with the
    -- comparison equivalence eliminated.
    abstract
      hit : (y : π' (suc (suc (suc n))) (Susp∙ (typ Y))) → isInKer boundary y →
        isInIm (H h (suc n)) y
      hit y q = T.map (λ { (v , e) → fst (Source.up (suc n)) v ,
        cong (fst (Target.up (suc n))) (cong (fst (F.A→B (suc n)))
          (Iso.ret (fst (Source.adj (suc n))) v) ∙ e)
          ∙ Iso.sec (fst (Target.adj (suc n))) y })
        (F.Ker-B→fib⊂Im-A→B n (fst (Target.down (suc n)) y)
          (sym (secEq (fst chart) _) ∙ cong (fst include) q ∙ pres1 (snd include)))

  module Right (m n : ℕ) (β : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
    private
      Eβ = suspMap m β
      module On (X : Pointed₀) where
        Z = Cubical.HITs.Susp.Susp∙ (typ X)
        A = ST.setTruncIso (botᵣIso {A = X} (suc n))
        B = ST.setTruncIso (botᵣIso {A = X} (suc m))

        abstract
          up : (x : π' (suc n) (Ω Z)) →
            ST.map (_∘∙ Eβ) (Iso.fun A x) ≡ Iso.fun B (ST.map (_∘∙ β) x)
          up = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
            (cong (Iso.fun (botᵣIso {A = X} (suc n)) f ∘∙_) (sym (P.With.to-normal β))
              ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl })
                , sym (rUnit refl)))

          down : (x : π' (suc (suc n)) Z) →
            Iso.inv B (ST.map (_∘∙ Eβ) x) ≡ ST.map (_∘∙ β) (Iso.inv A x)
          down x = cong (Iso.inv B)
            (cong (ST.map (_∘∙ Eβ)) (sym (Iso.sec A x)) ∙ up (Iso.inv A x)) ∙ Iso.ret B _

      module L = On X
      module R = On Y
      abstract
        post : (h : James) (x : π' (suc n) (Ω (Susp∙ (typ X)))) →
          fst (π'∘∙Hom m h) (ST.map (_∘∙ β) x) ≡
            ST.map (_∘∙ β) (fst (π'∘∙Hom n h) x)
        post h = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (sym (∘∙-assoc h f β))

    abstract
      natural : (h : James) (x : π' (suc (suc n)) (Susp∙ (typ X))) →
        fst (H h m) (ST.map (_∘∙ Eβ) x) ≡ ST.map (_∘∙ Eβ) (fst (H h n) x)
      natural h x = cong (Iso.fun R.B)
        (cong (fst (π'∘∙Hom m h)) (L.down x) ∙ post h (Iso.inv L.A x))
        ∙ sym (R.up (fst (π'∘∙Hom n h) (Iso.inv L.A x)))
