{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiveHopfCone where

-- The marked mod-five cofiber and the cohomology gap above it.
-- The latter holds with arbitrary abelian coefficients.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as PT
open import StemSeven.Cyclic120 using (module Chart)

private module FiveHopfChart where
  -- The two-cell presentation on the lowest homotopy group of T.
  -- Use the left cone point for excision and move to zero afterwards.
  open import Cubical.Foundations.Equiv using (secEq; retEq)
  open import Cubical.Data.Nat using (ℕ)
  open import Cubical.Data.Int using (ℤ; pos; ·Comm; ·suc→0)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  import Cubical.HITs.Pushout as P
  import Cubical.HITs.Truncation as Tr
  import Cubical.HITs.SetTruncation as S
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms
  open import Cubical.Algebra.Group.MorphismProperties
  open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; rUnitℤ·ℤ)
  open import Cubical.ZCohomology.GroupStructure using (_+ₖ_; lUnitₖ; rUnitₖ)
  open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
  open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
  open import SyntheticGeometry.ConnectedCover using (truncation-unit-connected)
  open import StemThree.CyclicPower using (module Generated)
  open import StemThree.CyclicCoordinateBound using (modulo)
  open import CellObstruction using (pointed)
  open import FiveHopfBase
  import SuspendedClasses
  import SphereAddition
  import ConeEdge
  open IsGroupHom
  open S using (∣_∣₂)

  private
    module M = ConeEdge.At 21 20 μ∙ bottom fibres
    module L = M.In 20 (19 , refl)
    module H = M.In 21 (18 , refl)
    module I₂ = M.In 22 (17 , refl)
    module G = GroupStr (snd L.H)
    module A = SphereAddition.At 20 K (isConnectedSubtr 3 19 bottom)
      (_+ₖ_ {n = 21}) (lUnitₖ 21) (rUnitₖ 21)

    i = π'∘∙Hom 20 ι
    c = truncation-unit-connected 23 {X = typ (S₊∙ 21)}
    e : GroupEquiv ℤGroup L.H
    e = compGroupEquiv (degree-basis 20) (BijectionIsoToGroupEquiv (bijIso i
      (post-injective 20 ι c) (post-surjective 20 ι (isConnectedFunSubtr 22 1 _ c))))
    basis = GroupEquiv→GroupHom e
    read = GroupEquiv→GroupHom (invGroupEquiv e)
    g = ∣ ι ∣₂

    plus : (S₊∙ 21 →∙ K) → (S₊∙ 21 →∙ K) → (S₊∙ 21 →∙ K)
    fst (plus f h) x = fst f x +ₖ fst h x
    snd (plus f h) = cong₂ (_+ₖ_ {n = 21}) (snd f) (snd h) ∙ lUnitₖ 21 _

    abstract
      acts : (z : fst L.H) → fst L.u z ≡ pos 5 ℤ[ L.H ]· z
      acts = S.elim (λ _ → S.isSetPathImplicit) λ f →
        let a = plus f f
            b = plus f a
            d = plus f b
            u = (∣ f ∣₂ G.·_)
        in A.addition f d (μ∙ ∘∙ f) (λ _ → refl)
          ∙ cong u (A.addition f b d (λ _ → refl) ∙ cong u
            (A.addition f a b (λ _ → refl) ∙ cong u
              (A.addition f f a (λ _ → refl) ∙ cong u (sym (G.·IdR ∣ f ∣₂)))))

      injective : isInjective L.u
      injective x p = sym (secEq (fst e) x) ∙ cong (fst basis)
        (·suc→0 (fst read x) 4 (·Comm (fst read x) (pos 5) ∙ ℤ·≡· (pos 5) (fst read x)
          ∙ sym (homPresℤ· read x (pos 5)) ∙ cong (fst read) (sym (acts x) ∙ p)
          ∙ pres1 (snd read))) ∙ pres1 (snd basis)

      one : fst basis (pos 1) ≡ g
      one = cong (fst i) (degree-basis-at-one 20) ∙ cong ∣_∣₂ (∘∙-idˡ ι)

      at : (z : ℤ) → fst basis z ≡ z ℤ[ L.H ]· g
      at z = cong (fst basis) (sym (rUnitℤ·ℤ z)) ∙ homPresℤ· basis (pos 1) z
        ∙ cong (z ℤ[ L.H ]·_) one

    V = π'Gr 20 M.Y
    b = M.L.A→B 20
    x = fst b g
    module U = GroupStr (snd V)

    abstract
      low : isSurjective b
      low = post-surjective 20 M.j
        (inrConnected 22 (λ _ → tt) μ (isConnected→isConnectedFun 22 bottom))

      killed : pos 5 ℤ[ V ]· x ≡ U.1g
      killed = sym (homPresℤ· b g (pos 5)) ∙ cong (fst b) (sym (acts g))
        ∙ pointed (M.j ∘∙ (μ∙ ∘∙ ι)) PT.∣ P.inl tt , funExt (λ z → sym (P.push (fst ι z))) ∣₁

    module Span = Generated V x 4 killed
    m = modulo 4
    module F = GroupStr (snd (ℤGroup/ 5))

    abstract
      covers : isSurjective Span.hom
      covers v = PT.map (λ { (w , t) →
        let z = fst read w in z ℤ[ ℤGroup/ 5 ]· (1 , tt) ,
          homPresℤ· Span.hom (1 , tt) z ∙ cong (z ℤ[ V ]·_) (U.·IdR x)
          ∙ sym (homPresℤ· b g z) ∙ cong (fst b) (sym (at z) ∙ secEq (fst e) w) ∙ t })
        (low v)

      zero : isInjective Span.hom
      zero a p = PT.rec (F.is-set _ _) (λ { (y , t) →
        sym (Chart.generates 4 _ idGroupEquiv a)
        ∙ sym (homPresℤ· m (pos 1) z) ∙ cong (fst m)
          (rUnitℤ·ℤ z ∙ sym (retEq (fst e) z) ∙ cong (fst read) (at z ∙ sym t ∙ acts y)
            ∙ homPresℤ· read y (pos 5))
        ∙ homPresℤ· m (fst read y) (pos 5)
        ∙ Chart.period 4 _ idGroupEquiv (fst m (fst read y)) })
        (L.exact (z ℤ[ L.H ]· g) (homPresℤ· b g z ∙ p))
        where z : ℤ
              z = pos (fst a)

    raw : GroupEquiv (ℤGroup/ 5) V
    raw = BijectionIsoToGroupEquiv (bijIso Span.hom zero covers)

    shift : M.Y ≡ T
    fst (shift i) = typ T
    snd (shift i) = snd M.j (~ i)

    abstract
      nullK : (n : ℕ) → isConnected 23 (typ (S₊∙ n)) → isContr (π' n K)
      nullK n a = 1π' n , S.elim (λ _ → S.isSetPathImplicit) λ f → sym (pointed f
        PT.∣ pt K , funExt (λ z → cong (Tr.rec (Tr.isOfHLevelTrunc 23) (fst f))
          (isContr→isProp a Tr.∣ z ∣ₕ Tr.∣ pt (S₊∙ n) ∣ₕ) ∙ snd f) ∣₁)

      raw-next : isContr (π' 22 M.Y)
      raw-next = 1π' 22 , λ y → PT.rec (S.squash₂ _ _) (λ { (w , t) →
        sym (pres1 (snd (M.L.A→B 21))) ∙ cong (fst (M.L.A→B 21))
          (isContr→isProp (nullK 22 (sphereConnected 22)) _ w) ∙ t }) (L.lifts injective y)

      raw-high : isContr (π' 23 M.Y)
      raw-high = 1π' 23 , λ y → PT.rec (S.squash₂ _ _) (λ { (w , t) →
        sym (pres1 (snd (M.L.A→B 22))) ∙ cong (fst (M.L.A→B 22))
          (isContr→isProp (nullK 23 (isConnectedSubtr 23 1 (sphereConnected 23))) _ w) ∙ t })
        (H.lifts (λ v _ → isContr→isProp (nullK 22 (sphereConnected 22)) v _) y)

      raw-last : isContr (π' 24 M.Y)
      raw-last = 1π' 24 , λ y → PT.rec (S.squash₂ _ _) (λ { (w , t) →
        sym (pres1 (snd (M.L.A→B 23))) ∙ cong (fst (M.L.A→B 23))
          (isContr→isProp (nullK 24 (isConnectedSubtr 23 2 (sphereConnected 24))) _ w) ∙ t })
        (I₂.lifts (λ v _ → isContr→isProp (nullK 23 (isConnectedSubtr 23 1 (sphereConnected 23))) v _) y)

  chart : GroupEquiv (ℤGroup/ 5) (π'Gr 20 T)
  chart = subst (λ Y → GroupEquiv (ℤGroup/ 5) (π'Gr 20 Y)) shift raw

  abstract
    next : isContr (π' 22 T)
    next = subst (λ Y → isContr (π' 22 Y)) shift raw-next

    high : isContr (π' 23 T)
    high = subst (λ Y → isContr (π' 23 Y)) shift raw-high

    last : isContr (π' 24 T)
    last = subst (λ Y → isContr (π' 24 Y)) shift raw-last

  private
    bottom-map : (i : I) → K →∙ shift i
    fst (bottom-map i) = fst j
    snd (bottom-map i) t = snd M.j ((~ i) ∧ t)

    along : (i : I) → GroupEquiv (ℤGroup/ 5) (π'Gr 20 (shift i))
    along i = transport-filler (λ i → GroupEquiv (ℤGroup/ 5) (π'Gr 20 (shift i))) raw i

  abstract
    mark : fst (fst chart) (1 , tt) ≡ ∣ j ∘∙ ι ∣₂
    mark = transport (λ i → fst (fst (along i)) (1 , tt) ≡ ∣ bottom-map i ∘∙ ι ∣₂) (U.·IdR x)

open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Foundations.Isomorphism using (Iso)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroup→Group)
open import HigherStems.ScalarComposition using (source-degree)
open import LoopDetection using (Killed)
open import FiveHopfBase public
open FiveHopfChart public
import FiveConeClearance as M

private
  w = j ∘∙ ι
  abstract
    lifts : PT.∥ w ∘∙ M.d ≡ const∙ _ T ∥₁
    lifts = Iso.fun ST.PathIdTrunc₀Iso
      (source-degree 20 5 w ∙ Chart.period 4 _ chart ST.∣ w ∣₂)

abstract
  all : (A : AbGroup ℓ-zero) → isContr (ST.∥ T →∙ EM∙ A 23 ∥₂)
  all A = PT.rec isPropIsContr (λ q →
    let module D = M.Over T connected chart next w (sym mark) high q
    in D.Maps.vanishes 24 D.clearance (EM∙ A 23) (isConnectedEM {G' = A} 23) (hLevelEM A 23)) lifts

  all-next : (A : AbGroup ℓ-zero) → isContr (ST.∥ T →∙ EM∙ A 24 ∥₂)
  all-next A = PT.rec isPropIsContr (λ q →
    let module D = M.Over T connected chart next w (sym mark) high q
    in D.Maps.vanishes 25 (D.clearance₂ last) (EM∙ A 24) (isConnectedSubtr 24 1 (isConnectedEM {G' = A} 24))
      (hLevelEM A 24)) lifts

  vanish : (A : AbGroup ℓ-zero) → Killed 5 (AbGroup→Group A) → isContr (ST.∥ T →∙ EM∙ A 23 ∥₂)
  vanish A _ = all A
