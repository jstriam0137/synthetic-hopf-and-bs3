{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesEtaOnto where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import Cubical.HITs.PropositionalTruncation as PT

private
  module JamesGraphEta where
    -- Let the second coordinate of the attaching graph admit a left
    -- inverse. Any loop-valued map which ignores the second coordinate
    -- on the product then factors through the graph with identity second
    -- coordinate. A shear equivalence turns this graph into an axis.
    open import Cubical.Foundations.Function using (_∘_; idfun)
    open import Cubical.Foundations.Equiv
    open import Cubical.Data.Sigma using (_×_; Σ-cong-equiv-snd)
    open import Cubical.Data.Unit using (Unit; tt)
    open import Cubical.HITs.Sn using (S₊; ptSn)
    import Cubical.HITs.Pushout as P
    import StemSeven.JamesShear as A
    open import StemSeven.JamesHalfEta using (Half; T; Factors; Bottom; half; module M)

    private
      X = S₊ 3
      Y = S₊ 2
      term : X → Unit
      term _ = tt

      Graph : (X → Y) → (X → X) → Type₀
      Graph a d = P.cofib (λ x → d x , a x)

      module Change (action : A.Action) where
        shear : (X × Y) ≃ (X × Y)
        shear = Σ-cong-equiv-snd (λ z → fst (fst action) z , A.pointwise action z)

        graph : (a : X → Y) → a ≡ fst A.W.w → Half ≃ Graph a (idfun X)
        graph a p = P.pushoutEquiv term M.bottom term (λ z → z , a z)
          (idEquiv X) (idEquiv Unit) shear refl
          (funExt λ z → cong (z ,_) (cong (λ f → fst f z) (snd action) ∙ cong (λ f → f z) (sym p)))

      Through : Type₀ → Type₀
      Through V = (t : V → T) (u : S₊ 6 → V) → Factors (t ∘ u)

      along : {V W : Type₀} → V ≃ W → Through V → Through W
      along e covers t u = subst Factors
        (funExt λ x → cong t (secEq e (u x))) (covers (t ∘ fst e) (invEq e ∘ u))

      pure : Bottom → (a : X → Y) → a ≡ fst A.W.w → Through (Graph a (idfun X))
      pure small a p t u = PT.rec PT.squash₁
        (λ α → along (Change.graph α a p) (half small) t u) A.exists

    module Cone {Z : Type₀} (h : X → Y × Z) (r : Z → X) where
      private
        a = fst ∘ h
        d = r ∘ snd ∘ h
        C = P.cofib h
        G = Graph a d

        reduce : C → G
        reduce (P.inl tt) = P.inl tt
        reduce (P.inr yz) = P.inr (r (snd yz) , fst yz)
        reduce (P.push x i) = P.push x i

      module Read (t : C → T) (s : Y → T)
        (on-product : (yz : Y × Z) → t (P.inr yz) ≡ s (fst yz)) where
        private
          next : G → T
          next (P.inl tt) = t (P.inl tt)
          next (P.inr xy) = s (snd xy)
          next (P.push x i) = (cong t (P.push x) ∙ on-product (h x)) i

          triangle : (c : C) → t c ≡ next (reduce c)
          triangle (P.inl tt) = refl
          triangle (P.inr yz) = on-product yz
          triangle (P.push x i) j = compPath-filler (cong t (P.push x)) (on-product (h x)) j i

        factor : Bottom → a ≡ fst A.W.w → d ≡ idfun X →
          (u : S₊ 6 → C) → Factors (t ∘ u)
        factor small att ret u = subst Factors (funExt λ x → sym (triangle (u x)))
          (subst (λ e → Through (Graph a e)) (sym ret) (pure small a att) next (reduce ∘ u))

private
  module JamesBottomSix where
    -- The suspension π₆ S² → π₇ S³ vanishes.  The suspended Hopf map
    -- after a suspension is detected by the Hopf invariant modulo two.
    open import Cubical.Foundations.Equiv using (invEq; secEq)
    open import Cubical.Data.Int using (ℤ; pos; abs; abs→⊎)
    open import Cubical.Data.Nat.Mod using (<→mod≡id)
    open import Cubical.Data.Nat.Order.Inductive using (<ᵗ→<)
    open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
    open import Cubical.Data.Sum.Base using (inl; inr)
    open import Cubical.HITs.Sn using (S₊∙)
    import Cubical.HITs.SetTruncation as ST
    open import Cubical.Homotopy.Group.Base
    open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
    open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
    open import Cubical.Homotopy.HopfInvariant.Homomorphism using (GroupHom-HopfInvariant-π')
    open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
    open import Cubical.Algebra.Group.Morphisms
    open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom; makeIsGroupHom)
    open import Cubical.Algebra.Group.Properties using (module GroupTheory)
    open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
    open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ→Fin; isHomℤ→Fin)
    open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ; rUnitℤ·; ℤ·-negsuc; distrℤ·)
    open import HopfLiftDesuspension using (lift-over-sphere; suspend-composite-at)
    import HopfKernel.WhiteheadSquare as Squares
    open Squares.Four using (whitehead-invariant)
    open import FiveSphereFactor using (five-four-square)
    open import SuspendedEtaChain using (η₃; η₄)
    open import StemSeven.JamesFibre using (Map; Chart)
    open import StemSeven.JamesThirdStem using (Third; AtOne)
    open import StemSeven.JamesEta using (module W₄)
    import StemSeven.JamesCoordinates as C
    import StemSeven.EtaPre as Pre
    import StemSeven.JamesSuspension as S

    private
      open IsGroupHom
      U = W₄.G
      V = W₄.GΣ
      T = π'Gr 7 (S₊∙ 4)
      module G = GroupStr (snd U)
      module R = GroupStr (snd V)
      module K = GroupStr (snd T)
      H = GroupHom-HopfInvariant-π' 2
      measure = compGroupHom W₄.E (π'∘∙Hom 7 η₄)

      quotient : GroupHom ℤGroup (ℤGroup/ 24)
      quotient = ℤ→Fin 23 , isHomℤ→Fin 23

      residue : (a : Fin 24) → fst quotient (pos (fst a)) ≡ a
      residue (n , p) = toℕ-injective {k = 24} (<→mod≡id n 24 (<ᵗ→< {n} {24} p))

      module Involution (x : fst T) (twice : x K.· x ≡ K.1g) where
        unit : (k : ℤ) → abs k ≡ 1 → k ℤ[ T ]· x ≡ x
        unit k p with abs→⊎ k 1 p
        ... | inl r = cong (_ℤ[ T ]· x) r ∙ K.·IdR _
        ... | inr r = cong (_ℤ[ T ]· x) r ∙ GroupTheory.·CancelL T x (K.·InvR x ∙ sym twice)

        two : (k : ℤ) → abs k ≡ 2 → k ℤ[ T ]· x ≡ K.1g
        two k p with abs→⊎ k 2 p
        ... | inl r = cong (_ℤ[ T ]· x) r ∙ cong (x K.·_) (K.·IdR _) ∙ twice
        ... | inr r = cong (_ℤ[ T ]· x) r ∙ ℤ·-negsuc T 1 x
          ∙ cong K.inv (cong (x K.·_) (K.·IdR x) ∙ twice) ∙ GroupTheory.inv1g T

    module On (q : Map) (s : Chart q) (e : Third) (one : AtOne q e) where
      private
        Q = ST.∣ q ∣₂
        x = fst measure Q
        eq = compGroupHom quotient (GroupEquiv→GroupHom e)
        pre = Pre.With.At.by q (S₊∙ 4)
        twice : x K.· x ≡ K.1g
        twice = sym (pres· (snd pre) ST.∣ η₄ ∣₂ ST.∣ η₄ ∣₂)
          ∙ cong (fst pre) (five-four-square ST.∣ η₄ ∣₂) ∙ pres1 (snd pre)
        module Power = Involution x twice
        χ : GroupHom ℤGroup T
        χ = (_ℤ[ T ]· x) , makeIsGroupHom (distrℤ· T x)
        value = compGroupHom H χ
        module D = C.On q s 6

        on-q : fst measure Q ≡ fst value Q
        on-q = sym (Power.unit (fst H Q) (S.unit q s))

        on-w : fst measure W₄.square ≡ fst value W₄.square
        on-w = cong (fst (π'∘∙Hom 7 η₄)) W₄.square-suspends-to-zero
          ∙ pres1 (snd (π'∘∙Hom 7 η₄))
          ∙ sym (Power.two (fst H W₄.square) whitehead-invariant)

        spans : (y : fst V) → Σ[ k ∈ ℤ ] fst W₄.E (k ℤ[ U ]· Q) ≡ y
        spans y = k , homPresℤ· W₄.E Q k ∙ cong (k ℤ[ V ]·_) (sym one)
          ∙ sym (homPresℤ· eq (pos 1) k) ∙ cong (fst eq) (rUnitℤ·ℤ k)
          ∙ cong (fst (fst e)) (residue (invEq (fst e) y)) ∙ secEq (fst e) y
          where k = pos (fst (invEq (fst e) y))

        agree : (z : fst U) → fst measure z ≡ fst value z
        agree z = PT.rec (ST.squash₂ _ _)
          (λ { (l , p) → sym (cong (fst measure) cancel)
            ∙ pres· (snd measure) d a ∙ cong₂ K._·_
              (cong (fst measure) (sym p) ∙ homPresℤ· measure W₄.square l
                ∙ cong (l ℤ[ T ]·_) on-w ∙ sym (homPresℤ· value W₄.square l)
                ∙ cong (fst value) p)
              (homPresℤ· measure Q k ∙ cong (k ℤ[ T ]·_) on-q
               ∙ sym (homPresℤ· value Q k)) ∙ sym (pres· (snd value) d a)
            ∙ cong (fst value) cancel }) (W₄.kernel→multiple d null)
          where
          span = spans (fst W₄.E z)
          k = fst span
          a = k ℤ[ U ]· Q
          d = z G.· G.inv a
          null : isInKer W₄.E d
          null = pres· (snd W₄.E) z _ ∙ cong (fst W₄.E z R.·_)
            (presinv (snd W₄.E) a ∙ cong R.inv (snd span)) ∙ R.·InvR _
          cancel : d G.· a ≡ z
          cancel = sym (G.·Assoc _ _ a) ∙ cong (z G.·_) (G.·InvL _) ∙ G.·IdR _

        kill : (f : S₊∙ 6 →∙ S₊∙ 3) →
          ST.∣ η₃ ∘∙ suspMap 5 f ∣₂ ≡ 1π' 7
        kill f = D.injective _ (cong (fst D.∂)
          (cong ST.∣_∣₂ (suspend-composite-at 3 6 η₃ (suspMap 5 f))
            ∙ agree ST.∣ suspMap 5 f ∣₂ ∙ cong (fst χ) (S.first-invariant ST.∣ f ∣₂)
            ∙ pres1 (snd χ)) ∙ pres1 (snd D.∂))

      vanishes : (f : S₊∙ 6 →∙ S₊∙ 2) → ST.∣ suspMap 5 f ∣₂ ≡ 1π' 7
      vanishes f = cong ST.∣_∣₂ (cong (suspMap 5) (sym (snd pair))
        ∙ suspend-composite-at 2 5 HopfMap (fst pair)) ∙ kill (fst pair)
        where pair = lift-over-sphere 3 f

-- Surjectivity of precomposition by η₆ : S⁷ → S⁶ on classes into S³.
-- In the graph-cone presentation of the relative fibre, the second
-- coordinate has a left inverse supplied by the quaternionic chart.
-- After the graph reduction only the bottom suspension is needed.
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.HITs.Susp using (merid; toSuspPointed)
open import Cubical.HITs.Wedge using (proj⋁ᵣ)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.Group.Morphisms using (isInIm)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
import JamesRimPrimaryLift as J
import RelativeBottomAxes as A
import RelativeBottomAxisCancellation as H
import StemSeven.JamesFibre as Canon
open import StemSeven.JamesFibre using (Map; Chart)
open import StemSeven.JamesThirdStem using (Third; AtOne; EtaOnto)
open import StemSeven.JamesEtaLift using (attaching)
open import StemSeven.JamesFibreEta using (FibreEta; from-fibre; byEta; realize)
open import StemSeven.JamesHalfEta using (Bottom; L; T; can-point; loop-connected; Factors)

private
  term : {X : Type₀} → X → Unit
  term _ = tt
  Z = S₊ 2 × A.North
  z = Iso.inv (IsoSphereJoin 1 1)
  h : S₊ 3 → Z
  h = H.horizontal ∘ z
  C : Pointed₀
  C = P.cofib h , P.inr (ptSn 2 , refl)

  -- A left inverse to the second graph coordinate.
  module Retraction (q : Map) (s : Chart q) where
    chart = fst (Canon.On.chart q s)
    r : A.North → S₊ 3
    r = invEq chart ∘ fst (boundary q)
    meridian : (x : S₊ 3) → snd (h x) ≡ fst (toSuspPointed (S₊∙ 3)) x
    meridian x = A.clutch (z x) A.s₀
      ∙ cong (λ t → merid t ∙ A.s₀) (Iso.sec (IsoSphereJoin 1 1) x)
    back : r ∘ snd ∘ h ≡ idfun (S₊ 3)
    back = funExt λ x → cong r (meridian x) ∙ retEq chart x

  -- Cancel the south wedge axis and replace the join with S³.
  module Axis = H.Cancel A.K∙ A.South∙ (A.right ∘ A.axes)
  proj : (w : A.Axes) → A.left (A.axes w) ≡
    (tt , proj⋁ᵣ {A = A.K∙} {B = A.South∙} w)
  proj (P.inl x) = refl
  proj (P.inr y) = refl
  proj (P.push tt i) = refl

  cone : typ C ≃ A.Model
  cone = compEquiv (P.pushoutEquiv term h term H.horizontal
    (isoToEquiv (invIso (IsoSphereJoin 1 1))) (idEquiv Unit) (idEquiv Z) refl refl)
    (compEquiv Axis.from-horizontal
      (P.pushoutEquiv _ _ (A.left ∘ A.axes) (A.right ∘ A.axes)
        (idEquiv _) (idEquiv _) (idEquiv _) (funExt λ w → sym (proj w)) refl))

  product : Z → typ J.Q.fib
  product yz = P.inr (fst yz) , snd yz

  cover : C →∙ J.Q.fib
  fst cover = A.to-fibre ∘ fst cone
  snd cover = retEq A.flatten (pt J.Q.fib)

  abstract
    connected : isConnectedFun 7 (fst cover)
    connected = isConnectedComp A.to-fibre (fst cone) 7
      (isConnectedComp (invEq A.flatten) A.embed 7
        (isEquiv→isConnected _ (snd (invEquiv A.flatten)) 7)
        (isConnectedPushout→ (A.left ∘ A.axes) (A.right ∘ A.axes) A.left A.right A.axes
          (idfun _) (idfun _) refl refl 6 A.axis-cover isConnectedId isConnectedId))
      (isEquiv→isConnected _ (snd cone) 7)

  read = J.realize ∘∙ cover
  bottom : S₊ 2 → T
  bottom y = fst J.read-word (P.inr y)

  on-product : (yz : Z) → fst read (P.inr yz) ≡ bottom (fst yz)
  on-product yz = cong (fst J.realize) (retEq A.flatten (product yz))

  through : (q : Map) → Chart q → Bottom → (u : S₊ 6 → typ C) → Factors (fst read ∘ u)
  through q s small = JamesGraphEta.Cone.Read.factor h (Retraction.r q s)
    (fst read) bottom on-product small (funExt attaching) (Retraction.back q s)

  -- The target is homogeneous, so this unpointed factorization is enough.
  pointed : (f : S₊∙ 6 →∙ L) → Factors (fst f) → isInIm byEta ST.∣ f ∣₂
  pointed f = PT.rec PT.squash₁ λ { (g , p) → PT.map
    (λ q → ST.∣ g , q ∣₂ , cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) p))
    (can-point {A = L} loop-connected (g (ptSn 5))) }

  stage : (q : Map) → Chart q → Bottom → (x : π' 6 C) →
    isInIm byEta (fst realize (fst (π'∘∙Hom 5 cover) x))
  stage q s small = ST.elim (λ _ → isProp→isSet PT.squash₁) λ u →
    subst (isInIm byEta) (cong ST.∣_∣₂ (∘∙-assoc J.realize cover u))
      (pointed (read ∘∙ u) (through q s small (fst u)))

relative : (q : Map) → Chart q → Bottom → FibreEta
relative q s small v = PT.rec PT.squash₁ (λ { (x , p) →
  subst (isInIm byEta) (cong (fst realize) p) (stage q s small x) })
  (post-surjective 5 cover connected v)

from-bottom : (q : Map) → Chart q → Bottom → EtaOnto
from-bottom q s small = from-fibre (relative q s small)

full : (q : Map) → Chart q → (e : Third) → AtOne q e → EtaOnto
full q s e one = from-bottom q s (JamesBottomSix.On.vanishes q s e one)
