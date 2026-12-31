{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module BinaryBockstein where

-- The integral Bockstein is the projection from the fibre of doubling.
-- It remains nonzero after reduction mod two.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.MorphismProperties

private module BocksteinCoefficients where
  -- Orient the single nonzero homotopy group of the coefficient fibre
  -- by the connecting image of the fundamental integral class.
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Equiv using (retEq)
  open import Cubical.Foundations.Isomorphism using (isoToEquiv)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ-gen-by-idfun; πₙ'Sⁿ≅ℤ-idfun∙)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.ZAction using (Iso-pres-gen₁)
  open import Cubical.ZCohomology.Properties using (Kn→ΩKn+10ₖ)
  open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
  open import HopfStable.Connectivity using (connected-pi'-contractible)
  open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
  open import PrimaryVanishing using (Free)
  import PrimaryVanishing
  import SphereLoopGenerator
  import CoefficientFibre
  import IntegralQuotient

  module At (n k : ℕ) where
    module A = CoefficientFibre.At n
    module B = A.For (suc k)
    open A using (L; d)
    open B using (module Q; module V; p; F)
    private
      D = S₊∙ d
      G = π'Gr (suc n) D
      H = π'Gr (suc n) L
      K = π'Gr n F
      α : D →∙ L
      α = A.up ∘ Tr.∣_∣ₕ , Kn→ΩKn+10ₖ d
      unit = S.∣ idfun∙ D ∣₂
      δ = Q.B→fib n

      abstract
        conn : isConnectedFun (4 + n) (fst α)
        conn = isConnectedComp A.up Tr.∣_∣ₕ _
          (isEquiv→isConnected _ (snd (isoToEquiv A.e)) _) (truncation-unit-connected _)

        integral : GroupEquiv G H
        integral = BijectionIsoToGroupEquiv (bijIso (π'∘∙Hom (suc n) α)
          (post-injective (suc n) α (subst (λ j → isConnectedFun j (fst α)) (+-comm 2 d) conn))
          (post-surjective (suc n) α (subst (λ j → isConnectedFun j (fst α)) (+-comm 1 d)
            (isConnectedFunSubtr (3 + n) 1 _ conn))))

        onto : isSurjective δ
        onto x = Q.Ker-fib→A⊂Im-B→fib n x
          (isContr→isProp (connected-pi'-contractible {A = L} n
            (subst (λ j → isConnected j (typ L)) (+-comm 2 (suc n)) A.connected)) _ _)

      z = fst (fst integral) unit
      degree = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv integral))
        (GroupIso→GroupHom (πₙ'Sⁿ≅ℤ (suc n)))

      module C = IntegralQuotient.At {H} {K} k z
        (Iso-pres-gen₁ G H unit (πₙ'Sⁿ-gen-by-idfun (suc n)) (GroupEquiv→GroupIso integral))
        degree (cong (fst (GroupIso→GroupHom (πₙ'Sⁿ≅ℤ (suc n)))) (retEq (fst integral) unit)
          ∙ πₙ'Sⁿ≅ℤ-idfun∙ (suc n)) δ onto
        (Q.Im-A→B⊂Ker-B→fib n _ T.∣ z , V.action (suc n) z ∣₁)
        (λ x h → T.map (λ { (v , t) → v , sym (V.action (suc n) v) ∙ t })
          (Q.Ker-B→fib⊂Im-A→B n x h)) using (chart)

    abstract
      chart : GroupEquiv (ℤGroup/ p) (π'Gr n F)
      chart = C.chart

      free : Free p (π'Gr n (Ω L))
      free = PrimaryVanishing.At.via p e (SphereLoopGenerator.free (suc n) (suc k))
        where
        e : GroupEquiv G (π'Gr n (Ω L))
        e = compGroupEquiv integral (GroupIso→GroupEquiv (compGroupIso (π'Gr≅πGr (suc n) L)
          (compGroupIso (invGroupIso (GrIso-πΩ-π {A = L} n)) (invGroupIso (π'Gr≅πGr n (Ω L))))))

open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (fiber; isEquiv; equiv-proof; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed; coHomFun∙; 0ₕ∙)
open import Cubical.ZCohomology.Properties using (Kn→ΩKn+10ₖ; ΩKn+1→Kn-refl)
open import FirstPostnikov using (projection)

import SphereReductionDomain
import StableFiberCohomology
import HopfInvariantOne.Geometry.InitialCoordinateParity as Read
open ST using (∣_∣₂)

module At (n : ℕ) where
  module C = BocksteinCoefficients.At n 0
  module A = C.A
  module B = C.B
  module I = SphereReductionDomain.At (suc n)
  private module H = Read.Sphere n using (coefficient; fundamental-nonzero)
  open I using (s; Z)
  open A using (L; d)
  open B using (F)
  K = EM∙ ℤ/2

  private
    e = invGroupEquiv (compGroupEquiv C.chart (GroupIso→GroupEquiv (π'Gr≅πGr n F)))
    v = projection n F B.conn ℤ/2 e
    abstract
      equiv : isEquiv (fst (fst v))
      equiv .equiv-proof y = Tr.rec t (λ z → z) (fst (snd v y)) ,
        λ x → cong (Tr.rec t (λ z → z)) (snd (snd v y) Tr.∣ x ∣)
        where
        t : isOfHLevel (3 + n) (fiber (fst (fst v)) y)
        t = isOfHLevelΣ (3 + n) B.trunc λ z →
          isOfHLevelPath (3 + n) (hLevelEM ℤ/2 (suc n)) (fst (fst v) z) y

    g : F ≃∙ K (suc n)
    g = (fst (fst v) , equiv) , snd (fst v)

    module E = StableFiberCohomology.At n (A.A.pow 2) (isConnectedSubtr d 1 A.connected) A.connected
      using (module AtDegree; p)
    module R = E.AtDegree ℤ/2 d (n , +-suc n (suc n)) using (module X; down; restrict; u)

    down : L →∙ Z
    down = A.down , ΩKn+1→Kn-refl d

  coefficient : F ≃∙ K (suc n)
  coefficient = g

  β : K (suc n) →∙ Z
  β = (down ∘∙ E.p) ∘∙ ≃∙map (invEquiv∙ g)

  private
    α : S₊∙ d →∙ L
    α = (A.up , Kn→ΩKn+10ₖ d) ∘∙ I.i

    h = s ∘∙ down
    f = A.A.pow 2

    abstract
      twice : (x : π' d (K d)) → pos 2 ℤ[ π'Gr (suc n) (K d) ]· x ≡ 1π' d
      twice x = sym (retEq (fst H.coefficient) _) ∙ cong (Cubical.Foundations.Equiv.invEq (fst H.coefficient))
        (homPresℤ· (GroupEquiv→GroupHom H.coefficient) x (pos 2)
          ∙ ℤ/2-elim {A = λ y → pos 2 ℤ[ ℤGroup/ 2 ]· y ≡ fzero} refl refl _
          ∙ sym (IsGroupHom.pres1 (snd H.coefficient)))
        ∙ retEq (fst H.coefficient) _

      zero : (x : coHomRed d ℤ/2 L) → coHomFun∙ d α (fst R.u x) ≡ 0ₕ∙ d
      zero = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ∣_∣₂ (∘∙-assoc u f α)
        ∙ cong (fst (π'∘∙Hom (suc n) u)) (B.V.action (suc n) ∣ α ∣₂)
        ∙ homPresℤ· (π'∘∙Hom (suc n) u) ∣ α ∣₂ (pos 2)
        ∙ twice _

      live : ¬ (∣ h ∘∙ E.p ∣₂ ≡ 0ₕ∙ d)
      live t = T.rec Empty.isProp⊥ (λ { (v , e) → H.fundamental-nonzero
        (sym I.reads ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} d)
          (funExt λ x → cong (fst s) (sym (Iso.ret A.e (fst I.i x)))))
        ∙ cong (coHomFun∙ d α) (sym e ∙ sym (R.restrict v)) ∙ zero (R.down v)) })
        (R.X.kernel-to-image ∣ h ∣₂ t)

  abstract
    nonzero : ¬ (∣ s ∘∙ β ∣₂ ≡ 0ₕ∙ d)
    nonzero t = live
      (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} d)
        (funExt λ x → cong (fst (h ∘∙ E.p)) (sym (retEq (fst g) x))))
       ∙ cong (coHomFun∙ d (≃∙map g)) t
       ∙ cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} d) refl))
