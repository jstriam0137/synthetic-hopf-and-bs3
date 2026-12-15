{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OctonionicBoundary where

-- For a projection S¹⁵ → S⁸ with fibre S⁷, use the suspension unit
-- followed by the boundary as the canonical chart on the fibre.
-- In that chart the boundary reads off the suspended coordinate.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso; invIso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP; ≡-×)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ⁻; botᵣIso; bot□; hom-botᵣ⁻'; suspMapπ'Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Exact using (SES→isEquiv)
open import Cubical.Algebra.Group.Instances.Unit using (isContr→≡UnitGroup)
open import Cubical.Algebra.AbGroup.Base using (Group→AbGroup)
open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory)
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
open import HopfInvariantOne.Geometry.BoundaryFiber using (module BoundaryFiber)
import StemSeven.SphereRecognition as Recognition

private
  S = S₊∙ 7
  Y = Ω (S₊∙ 8)
  unit = toSuspPointed S

  module At {X Z : Pointed₀} (u : X →∙ Z) where
    module L = π'LES u
    abstract
      induces : isConnected 9 (typ L.fib) → isEquiv (fst (π'∘∙Hom 6 u))
      induces connected = SES→isEquiv
        (isContr→≡UnitGroup (connected-pi'-contractible {A = L.fib} 6 connected))
        (isContr→≡UnitGroup (connected-pi'-contractible {A = L.fib} 5
          (isConnectedSubtr 8 1 connected)))
        (L.fib→A 6) (L.A→B 6) (L.B→fib 5)
        (L.Ker-A→B⊂Im-fib→A 6) (L.Ker-B→fib⊂Im-A→B 5)

  abstract
    unit-iso : isEquiv (fst (π'∘∙Hom 6 unit))
    unit-iso = At.induces unit
      (isConnectedSubtr 9 5 (isConnectedσ 6 {A = S} (sphereConnected 7) (pt Y)))

    small : isContr (π' 7 (S₊∙ 15))
    small = connected-pi'-contractible {A = S₊∙ 15} 6 (isConnectedSubtr 9 7 (sphereConnected 15))

module Given (σ : S₊∙ 15 →∙ S₊∙ 8) (s : T.∥ π'LES.fib σ ≃∙ S ∥₁) where
  private
    module P = π'LES σ
    F = P.fib
    β : Y →∙ F
    β = boundary σ
    module Q = π'LES β
    module K = BoundaryFiber σ

    abstract
      beta-iso : isEquiv (fst (π'∘∙Hom 6 β))
      beta-iso = At.induces β (isConnectedRetractFromIso 9
        (equivToIso (fst K.canonical-equivalence))
        (isConnectedSubtr 9 6 (isConnectedPath 15 (sphereConnected 15) _ _)))

      recognize : isEquiv (fst (β ∘∙ unit))
      recognize = Recognition.On.recognizes 6 F (β ∘∙ unit) s
        (subst isEquiv (funExt (ST.elim (λ _ → ST.isSetPathImplicit)
          (λ u → cong ST.∣_∣₂ (sym (∘∙-assoc β unit u)))))
          (snd (compEquiv (fst (π'∘∙Hom 6 unit) , unit-iso) (fst (π'∘∙Hom 6 β) , beta-iso))))

    chart : S ≃∙ F
    chart = (fst (β ∘∙ unit) , recognize) , snd (β ∘∙ unit)

  module In (n : ℕ) where
    A = π'Gr (suc n) (S₊∙ 8)
    B = π'Gr (suc n) (S₊∙ 15)
    D = π'Gr n S
    post = P.A→B (suc n)
    E : GroupHom D A
    E = suspMapπ'Hom {A = S} n

    private
      module U = GroupStr (snd A)
      module V = GroupStr (snd (π'Gr n F))
      module W = AbGroupTheory (Group→AbGroup A (π'-comm n {A = S₊∙ 8}))
      open IsGroupHom
      adj : GroupIso A (π'Gr n Y)
      fst adj = ST.setTruncIso (invIso (botᵣIso {A = S} (suc n)))
      snd adj = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
        (λ f g → cong ST.∣_∣₂ (hom-botᵣ⁻' {A = S} n f g)))
      to-loop = GroupIso→GroupHom adj
      coord = fst (π'Iso n chart)
      read = compGroupHom to-loop (Q.A→B n)
      high = ST.setTruncIso (botᵣIso {A = S₊∙ 14} (suc n))
      change = fst (π'Iso (suc n) chart)
      proj : F →∙ S₊∙ 15
      proj = fst , refl
      incl = P.fib→A (suc n)

      abstract
        -- The fibre inclusion factors through a null map S⁷ → S¹⁵.
        on-sphere : (u : π' (suc (suc n)) S) → isInKer incl (fst change u)
        on-sphere = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
          cong ST.∣_∣₂ (sym (∘∙-assoc proj (≃∙map chart) f))
          ∙ cong (ST.map (_∘∙ f)) (isContr→isProp small ST.∣ proj ∘∙ ≃∙map chart ∣₂ (1π' 7))
          ∙ cong ST.∣_∣₂ (ΣPathP (refl , sym (rUnit refl)))

        null : (x : π' (suc (suc n)) F) → isInKer incl x
        null x = cong (fst incl) (sym (secEq change x)) ∙ on-sphere (invEq change x)

        mono : isInjective post
        mono x p = T.rec (ST.squash₂ _ _) (λ { (u , r) → sym r ∙ null u })
          (P.Ker-A→B⊂Im-fib→A (suc n) x p)

        section : (t : fst D) → fst read (fst E t) ≡ fst coord t
        section = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong ST.∣_∣₂ (cong (β ∘∙_) (cong (botᵣ⁻ {A = S} (suc n)) (bot□ n u)
            ∙ Iso.ret (botᵣIso {A = S} (suc n)) (unit ∘∙ u)) ∙ sym (∘∙-assoc β unit u))

        -- The actual fibre of β is ΩS¹⁵, compatibly with Ωσ.
        natural : (z : fst B) →
          fst to-loop (fst post z) ≡ fst (π'∘∙Hom n (Ω→ σ)) (Iso.inv high z)
        natural = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
          cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
            (funExt (λ x → Ω→∘ σ u (fst (toSuspPointed (S₊∙ (suc n))) x))))

        align : (v : π' (suc n) Q.fib) →
          fst (π'∘∙Hom n (Ω→ σ)) (fst (fst (π'Iso n K.canonical-equivalence)) v)
            ≡ fst (Q.fib→A n) v
        align = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
          (sym (∘∙-assoc (Ω→ σ) (≃∙map K.canonical-equivalence) u)
            ∙ cong (_∘∙ u) K.projection-square)

        zero-on-post : (z : fst B) → isInKer read (fst post z)
        zero-on-post z = Q.Im-fib→A⊂Ker-A→B n (fst to-loop (fst post z))
          T.∣ invEq e (Iso.inv high z) ,
            sym (align (invEq e (Iso.inv high z)))
            ∙ cong (fst (π'∘∙Hom n (Ω→ σ))) (secEq e (Iso.inv high z))
            ∙ sym (natural z) ∣₁
          where
          e : π' (suc n) Q.fib ≃ π' (suc n) (Ω (S₊∙ 15))
          e = fst (π'Iso n K.canonical-equivalence)

        exact : (x : fst A) → isInKer read x → isInIm post x
        exact x p = T.map (λ { (v , q) → recover v q })
          (Q.Ker-A→B⊂Im-fib→A n (fst to-loop x) p)
          where
          recover : (v : π' (suc n) Q.fib) → fst (Q.fib→A n) v ≡ fst to-loop x →
            Σ[ z ∈ fst B ] (fst post z ≡ x)
          recover v p = Iso.fun high w , sym (Iso.ret (fst adj) _)
            ∙ cong (Iso.inv (fst adj)) (natural (Iso.fun high w)
              ∙ cong (fst (π'∘∙Hom n (Ω→ σ))) (Iso.ret high w) ∙ align v ∙ p)
            ∙ Iso.ret (fst adj) x
            where
            w : π' (suc n) (Ω (S₊∙ 15))
            w = fst (fst (π'Iso n K.canonical-equivalence)) v

    assemble : GroupHom (DirProd B D) A
    fst assemble (b , d) = fst post b U.· fst E d
    snd assemble = makeIsGroupHom λ { (b , d) (c , h) →
      cong₂ U._·_ (pres· (snd post) b c) (pres· (snd E) d h)
      ∙ W.comm-4 (fst post b) (fst post c) (fst E d) (fst E h) }

    private
      abstract
        unique : isInjective assemble
        unique (b , d) p = ≡-× (mono b b-zero) d-zero
          where
          d-zero : d ≡ 1π' (suc n)
          d-zero = sym (retEq coord d) ∙ cong (invEq coord)
            (sym (section d) ∙ sym (V.·IdL _) ∙ cong (V._· fst read (fst E d))
              (sym (zero-on-post b))
            ∙ sym (pres· (snd read) _ _) ∙ cong (fst read) p ∙ pres1 (snd read)
            ∙ sym (pres1 (snd (π'Iso n chart)))) ∙ retEq coord (1π' (suc n))
          b-zero : isInKer post b
          b-zero = sym (U.·IdR _) ∙ cong (fst post b U.·_)
            (sym (cong (fst E) d-zero ∙ pres1 (snd E))) ∙ p

        onto : isSurjective assemble
        onto a = T.map (λ { (b , r) → (b , d) , cong (U._· z) r
          ∙ sym (U.·Assoc _ _ _) ∙ cong (a U.·_) (U.·InvL z) ∙ U.·IdR a })
          (exact diff in-kernel)
          where
          d : fst D
          d = invEq coord (fst read a)
          z : fst A
          z = fst E d
          diff : fst A
          diff = a U.· U.inv z
          in-kernel : isInKer read diff
          in-kernel = pres· (snd read) a _ ∙ cong (fst read a V.·_)
            (presinv (snd read) z ∙ cong V.inv (section d ∙ secEq coord _)) ∙ V.·InvR _

      bijection : BijectionIso (DirProd B D) A
      BijectionIso.fun bijection = assemble
      BijectionIso.inj bijection = unique
      BijectionIso.surj bijection = onto

    splitting : GroupEquiv (DirProd B D) A
    splitting = BijectionIsoToGroupEquiv bijection

    formula : (b : fst B) (d : fst D) →
      fst (fst splitting) (b , d) ≡ fst post b U.· fst E d
    formula b d = refl
