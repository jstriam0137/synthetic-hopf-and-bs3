{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixMooreValue where

-- The Moore obstruction for η₉ and the exact Toda bracket
-- ⟨ν₆,η₉,2⟩ in π₁₁(S⁶). The coefficient of the Whitehead square
-- is determined uniquely, including its sign.
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim; ℤGroup/_)
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv; compGroupEquiv; invGroupEquiv; GroupEquiv→GroupHom; makeIsGroupHom)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; isMono; isInKer; IsGroupHom; BijectionIso)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; ℤ·≡·; distrℤ·; rUnitℤ·; rUnitℤ·ℤ)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Data.Int using (pos; abs; ·lCancel; ·rCancel; ℤ)
open import Cubical.Data.Nat using (ℕ; suc; snotz)
open import Cubical.Data.Sigma using (_×_; ≡-×; Σ≡Prop)
open import Cubical.Data.Unit using (tt)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Prelude
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (1π'; π'Gr; π'∘∙Hom; π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Relation.Nullary using (¬_)
import ConeRecovery
import HigherStems.TodaNaturality as Natural
import StemSeven.JamesStage as Stage
import StemSeven.SixSplit as Split
import TodaAdjunction
import TodaCoset
import TodaLastCone
import TodaOrientedBoundary as Boundary
open import HigherStems.ScalarComposition using (degree; source-degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class; suspended-source-degree)
open import HopfInvariantOne.Geometry.CofiberCounit using (connecting∙)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import HopfLiftDesuspension using (suspend-composite-at)
open import HopfStable.PositiveHopf using (degree-basis)
open import LowProducts using (ν; η)
open import StableSecond using (second-stem)
open import StableStems.Vanishing using (fifth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.SixRimInjection using (module W; H)
open import StemSeven.TorsionTransfer using (module Torsion)
open import StemThree.CyclicCoordinateBound using (modulo; modulo-zero-multiple)
open import SuspendedClasses using (normalize)
open import ThreeByThree using (send)
open import UnstableClient using (nine-five; first-at-one; first; fourth-stem)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Foundations.Univalence using (hPropExt)
import Cubical.Data.Sum.Base as Sum
open import HopfKernel.WhiteheadSquare using (module Six)
open import StemThree.CyclicPower using (module Generated)
open IsGroupHom

module Detect where

  -- For a bracket ⟨i f,g,m⟩ the boundary of its negative is m times
  -- a lift of f g.  If the fibre group has no m-torsion, divisibility
  -- by m would make this lift a boundary and hence force f g = 0.

  Cancellable : ℕ → Group₀ → Type₀
  Cancellable m A = (x y : fst A) → pos m ℤ[ A ]· x ≡ pos m ℤ[ A ]· y → x ≡ y

  abstract
    integer : {A : Group₀} (f : GroupHom A ℤGroup) → isMono f →
      (k : ℕ) → Cancellable (suc k) A
    integer f mono k x y e = mono (·lCancel (pos (suc k)) (fst f x) (fst f y)
      (ℤ·≡· (pos (suc k)) (fst f x) ∙ sym (homPresℤ· f x (pos (suc k)))
        ∙ cong (fst f) e ∙ homPresℤ· f y (pos (suc k))
        ∙ sym (ℤ·≡· (pos (suc k)) (fst f y))) (λ p → snotz (cong abs p)))

  module Along {n : ℕ} {X Y C : Pointed₀} (i : X →∙ Y) (f : C →∙ X)
    (g : S₊∙ (suc n) →∙ C) (m : ℕ) where
    module A = Boundary.At n i
    module D = A.D
    module K = D.For.U f g (degree n m)
    p = D.L.fib→A n

    private
      abstract
        projects : (y : fst D.H) → isInKer p (fst A.δ y)
        projects = S.elim (λ _ → S.isSetPathImplicit) λ u →
          cong ∣_∣₂ (constantPointed≡ _ refl)

    abstract
      indivisible : isConnected 3 (typ Y) → isConnectedFun 3 (fst i) →
        Cancellable m D.K → ¬ (∣ f ∘∙ g ∣₂ ≡ 1π' (suc n)) →
        (x : fst D.H) → K.Member x → (z : fst D.H) →
        ¬ (A.Z.inv x ≡ pos m ℤ[ D.H ]· z)
      indivisible cy ci cancel nz x t z e = T.rec Empty.isProp⊥ (λ { (v , q , r) →
        nz (sym q ∙ cong (fst p) (cancel ∣ v ∣₂ (fst A.δ z)
          (sym (source-degree n m v) ∙ r ∙ cong (fst A.δ) e ∙ homPresℤ· A.δ z (pos m)))
          ∙ projects z) }) (Boundary.witness n i cy ci f g (degree n m) x t)

module Rim where

  -- The rim of J₂(S⁵) has π₉ ≅ ℤ.  Its bottom map kills ν₅η₈,
  -- the nonzero class of π₉(S⁵).  The connecting map therefore
  -- detects an odd Toda value before applying the loop comparison.
  open import StemSeven.FourthStem using (q)

  module M = Stage.At 3
  module D = Detect.Along M.bottom (ν 0) (η 5) 2
  module R = M.InDegree 9
  module K = D.K
  f = M.bottom ∘∙ ν 0
  g = η 5
  h = degree 8 2

  private
    module A = M.InDegree 8
    u = A.equiv (4 , refl)
    Z = π'Gr 8 M.Q.fib

    abstract
      connected : isConnected 4 (typ M.stage)
      connected = isConnectedFun→isConnected 4 (isConnectedComp (λ _ → tt) (fst M.read) 4
        (isConnected→isConnectedFun 4 (isConnectedPath 4 (isConnectedSubtr 5 2 (sphereConnected 6)) _ _))
        (isConnectedFunSubtr 4 11 _ M.read-connected))

      inclusion : isConnectedFun 3 (fst M.bottom)
      inclusion = isConnectedFunCancel' (fst M.bottom) (λ _ → tt) 3
        (isConnected→isConnectedFun 4 connected)
        (isConnected→isConnectedFun 3 (isConnectedSubtr 3 3 (sphereConnected 5)))

    bij : BijectionIso (π'Gr 8 (S₊∙ 9)) Z
    BijectionIso.fun bij = π'∘∙Hom 8 M.rim
    BijectionIso.inj bij = post-injective 8 M.rim (isConnectedFunSubtr 11 2 _ M.rim-connected)
    BijectionIso.surj bij = post-surjective 8 M.rim (isConnectedFunSubtr 10 3 _ M.rim-connected)
    e = invGroupEquiv (compGroupEquiv (degree-basis 8) (BijectionIsoToGroupEquiv bij))
    coord = GroupEquiv→GroupHom e

    abstract
      mono : isMono coord
      mono {x} {y} r = sym (retEq (fst e) x) ∙ cong (invEq (fst e)) r ∙ retEq (fst e) y

      mark : fst (fst nine-five) (1 , tt) ≡ ∣ ν 0 ∘∙ η 5 ∣₂
      mark = cong (fst (suspMapπ'Hom {A = S₊∙ 4} 7))
        (cong (fst (π'∘∙Hom 7 q)) (first-at-one 4))
        ∙ cong ∣_∣₂ (suspend-composite-at 6 7 q (η 4))

      nonzero : ¬ (∣ ν 0 ∘∙ η 5 ∣₂ ≡ 1π' 9)
      nonzero z = snotz (cong fst (sym (retEq (fst nine-five) (1 , tt))
        ∙ cong (invEq (fst nine-five)) (mark ∙ z ∙ sym (pres1 (snd nine-five)))
        ∙ retEq (fst nine-five) (0 , tt)))

      left : ∣ f ∘∙ g ∣₂ ≡ 1π' 9
      left = sym (retEq (fst u) _) ∙ cong (invEq (fst u))
        (isContr→isProp (fourth-stem 0) _ _) ∙ retEq (fst u) _

      right : ∣ g ∘∙ h ∣₂ ≡ 1π' 9
      right = source-degree 8 2 g ∙ Chart.period 1 _ (first 5) ∣ g ∣₂

  abstract
    exists : T.∥ K.Candidate ∥₁
    exists = K.from-null-classes left right

    indivisible : (x : K.Classes) → K.Member x → (y : K.Classes) →
      ¬ (D.A.Z.inv x ≡ pos 2 ℤ[ D.D.H ]· y)
    indivisible = D.indivisible (isConnectedSubtr 3 1 connected) inclusion
      (Detect.integer coord mono 1) nonzero

module Triple where

  -- Every value of ⟨ν₆,η₉,2⟩ is an odd multiple of [ι₆,ι₆].
  -- The two indeterminacy terms are the doubles and a torsion
  -- subgroup of π₁₁(S⁶) ≅ ℤ, respectively.

  d = degree 9 2
  module Coset = TodaCoset.For (ν 1) (η 6) d
  module K = Coset.B.K
  A = π'Gr 10 (S₊∙ 6)
  module G = GroupStr (snd A)
  Coefficient : fst A → Type₀
  Coefficient x = Σ[ k ∈ ℤ ] (fst (modulo 1) k ≡ fone) × (k ℤ[ A ]· W.square ≡ x)
  Odd : fst A → Type₀
  Odd x = T.∥ Coefficient x ∥₁

  private

    module P = Natural.Post Rim.M.read Rim.f Rim.g Rim.h using (class-map; member)
    module Adj = TodaAdjunction.On {a = 8} {b = 8} {c = 7} (S₊∙ 5)
      (Rim.M.read ∘∙ Rim.f) Rim.g Rim.h (ν 1) (η 6) d using (send)
    e = Rim.R.equiv (3 , refl)
    up = Rim.R.realize
    down = invEq (fst e)
    double = Torsion.scale A (π'-comm 9 {A = S₊∙ 6}) 2
    half : GroupHom A ℤGroup
    half = (λ x → fst (fst (fst Split.chart) x)) , makeIsGroupHom λ x y → cong fst (pres· (snd Split.chart) x y)
    multiples : GroupHom ℤGroup A
    multiples = (_ℤ[ A ]· W.square) , makeIsGroupHom (distrℤ· A W.square)

    abstract
      mono : isMono half
      mono {x} {y} p = sym (retEq (fst Split.chart) x) ∙ cong (invEq (fst Split.chart))
        (≡-× p (isContr→isProp (fifth-stem 0) _ _)) ∙ retEq (fst Split.chart) y

      left : (x : fst A) → fst Coset.pre x ≡ fst double x
      left = S.elim (λ _ → S.isSetPathImplicit) (suspended-source-degree 9 2)

      right : (x : fst Coset.R) → isInKer Coset.post x
      right x = Detect.integer half mono 1 (fst Coset.post x) (1π' 11)
        (send {n = 2} Coset.post x (Chart.period 1 _ (second-stem 5) x)
          ∙ sym (rUnitℤ· A (pos 2)))

      realize : (x : Rim.K.Classes) → Rim.K.Member x → K.Member (fst up (Rim.D.A.Z.inv x))
      realize x m = subst K.Member (sym (presinv (snd up) x))
        (Adj.send (Rim.M.InDegree.realize-bottom 7 ∣ ν 0 ∣₂)
          (cong ∣_∣₂ (normalize 8 Rim.g)) (ordinary-degree-class 8 2) (P.class-map x)
          (P.member x m))

      compare : (x : Rim.K.Classes) → Rim.K.Member x → (y : fst A) → K.Member y →
        (v : fst A) → ¬ (y ≡ fst double v)
      compare x m y n v z = T.rec Empty.isProp⊥ (λ { (a , b , t) →
        let w = a G.· v in
        Rim.indivisible x m (down w) (sym (retEq (fst e) (Rim.D.A.Z.inv x)) ∙ cong down
          (sym t ∙ cong₂ G._·_ (left a) (cong (y G.·_) (right b) ∙ G.·IdR y ∙ z) ∙ sym (pres· (snd double) a v)
            ∙ cong (fst double) (sym (secEq (fst e) w))
            ∙ sym (homPresℤ· up (down w) (pos 2))) ∙ retEq (fst e) (pos 2 ℤ[ Rim.D.D.H ]· down w)) })
        (Coset.difference (y , n) (fst up (Rim.D.A.Z.inv x) , realize x m))

    abstract
      even : (k : ℤ) → isInKer (modulo 1) k →
        Σ[ v ∈ fst A ] fst multiples k ≡ fst double v
      even k p = let j , t = modulo-zero-multiple 1 k p in
        fst multiples j , cong (fst multiples) (sym t ∙ ℤ·≡· j (pos 2))
          ∙ homPresℤ· multiples (pos 2) j ∙ sym (homPresℤ· double W.square j)

  abstract
    indivisible : (x : fst A) → K.Member x → (v : fst A) → ¬ (x ≡ pos 2 ℤ[ A ]· v)
    indivisible x m v z = T.rec Empty.isProp⊥ (λ { (y , t) → compare y t x m v z }) Rim.exists

    odd : (x : fst A) → K.Member x → Odd x
    odd x m = T.map (λ { (k , t) → k , ℤ/2-elim
      {A = λ j → fst (modulo 1) k ≡ j → j ≡ fone}
      (λ p → let v , q = even k p in Empty.rec (indivisible x m v (sym t ∙ q)))
      (λ _ → refl) (fst (modulo 1) k) refl , t })
      (W.kernel→multiple x (isContr→isProp (fifth-stem 0) _ _))

  private
    module Z = GroupStr (snd ℤGroup)
    module Bit = GroupStr (snd (ℤGroup/ 2))
    four = ℤGroup/ 4
    module Twice = Generated four (2 , tt) 1 refl using (hom)

    abstract
      unique : (x : fst A) → isProp (Coefficient x)
      unique x (k , p , q) (l , r , s) = Σ≡Prop
        (λ _ → isProp× (Bit.is-set _ _) (G.is-set _ _))
        (·rCancel (fst H W.square) k l
          (ℤ·≡· k (fst H W.square) ∙ sym (homPresℤ· H W.square k)
            ∙ cong (fst H) (q ∙ sym s) ∙ homPresℤ· H W.square l ∙ sym (ℤ·≡· l (fst H W.square)))
          (λ e → snotz (sym Six.whitehead-invariant ∙ cong abs e)))

      translate : (x y : fst A) → Coefficient x → Coefficient y → K.Member x → K.Member y
      translate x y (k , p , q) (l , r , s) m =
        let v , t = even (l Z.· Z.inv k)
              (pres· (snd (modulo 1)) l (Z.inv k) ∙ cong₂ Bit._·_ (r ∙ sym p)
                (presinv (snd (modulo 1)) k) ∙ Bit.·InvR (fst (modulo 1) k))
            z : fst Coset.R
            z = 1π' 11
        in subst K.Member
          (cong₂ G._·_ (left v ∙ sym t ∙ pres· (snd multiples) l (Z.inv k)
             ∙ cong₂ G._·_ s (presinv (snd multiples) k ∙ cong G.inv q))
             (cong (x G.·_) (right z) ∙ G.·IdR x)
           ∙ sym (G.·Assoc y (G.inv x) x) ∙ cong (y G.·_) (G.·InvL x) ∙ G.·IdR y)
          (Coset.translate (x , m) v z)

      residue : fst (modulo 3) (fst H W.square) ≡ (2 , tt)
      residue = Sum.rec (λ p → cong (fst (modulo 3)) p ∙ (refl {x = fst (modulo 3) (pos 2)}))
        (λ p → cong (fst (modulo 3)) p ∙ (refl {x = fst (modulo 3) (ℤ.negsuc 1)})) Six.whitehead-invariant-signed

  abstract
    coefficient : (x : fst A) → K.Member x → Coefficient x
    coefficient x m = T.rec (unique x) (λ w → w) (odd x m)

    exact : (x : fst A) → K.Member x ≡ Coefficient x
    exact x = hPropExt T.squash₁ (unique x) (coefficient x) λ v →
      T.rec T.squash₁ (λ { (w , t) → let m = realize w t in
        translate (fst up (Rim.D.A.Z.inv w)) x (coefficient _ m) v m }) Rim.exists

    square : K.Member W.square
    square = transport (sym (exact W.square)) (pos 1 , refl , G.·IdR W.square)

    hopf : (x : fst A) → K.Member x → fst (modulo 3) (fst H x) ≡ (2 , tt)
    hopf x m = let k , r , t = coefficient x m in
      cong (fst (modulo 3)) (cong (fst H) (sym t) ∙ homPresℤ· H W.square k)
      ∙ homPresℤ· (modulo 3) (fst H W.square) k
      ∙ cong (k ℤ[ four ]·_) residue
      ∙ sym (homPresℤ· Twice.hom fone k)
      ∙ cong (fst Twice.hom) (sym (homPresℤ· (modulo 1) (pos 1) k)
        ∙ cong (fst (modulo 1)) (rUnitℤ·ℤ k) ∙ r)

-- The two-cell obstruction does not depend on a choice of η extension.
open Triple public using (d; odd)
open Triple using (A; indivisible)

module L = TodaLastCone.For (ν 1) (η 6) d
open L.M public using () renaming (Cofiber to M; quotient to j)
q = connecting∙ (fst d)
Extension : (M →∙ S₊∙ 9) → Type₀
Extension u = ∣ u ∘∙ j ∣₂ ≡ ∣ η 6 ∣₂

abstract
  nonzero : (u : M →∙ S₊∙ 9) → Extension u →
    ¬ (∣ ν 1 ∘∙ u ∣₂ ≡ ∣ const∙ M (S₊∙ 6) ∣₂)
  nonzero u r z = T.rec Empty.isProp⊥ (λ p →
    let a , t = ConeRecovery.For.recover d u (η 6) p in
    indivisible (1π' 11) (transport (sym L.criterion)
      T.∣ a , cong (λ w → ∣ ν 1 ∘∙ w ∣₂) t ∙ z ∣₁)
      (1π' 11) (sym (rUnitℤ· A (pos 2)))) (Iso.fun S.PathIdTrunc₀Iso r)
