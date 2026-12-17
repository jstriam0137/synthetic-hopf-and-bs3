{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiveImage where

-- The two obstructions in passing from ΩS⁵ to the fibre of
-- J₂(S⁴) → S⁸ cost a single factor of two.  The collapse of a
-- second-stage lift is detected by H₂ on the original class.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Data.Int using (ℤ; pos)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP; _×_)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; south; merid; toSuspPointed)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; botᵣ)
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom; GroupHom; isInIm; isInKer; isInjective; isSurjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·ℤ)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)

open import StemSeven.JamesInteger using (G; U; degree; u; axis; number; normalized; word; project)
import StemSeven.JamesReading as J
import StemSeven.JamesBottomCollapse as B
import StemSeven.JamesBottomCover as Cover
import StemSeven.EtaPre as Pre
import StemSeven.JamesFiniteNull as N
import StemSeven.JamesFinite as F
import NineGeometricCover as C
open import StableSecond using (second-stem)
open import MarkedSixth using (sixth-stem)
open import StemSeven.Cyclic120 using (module Chart)
open import SevenFibreHopf using (module Adj)
import FiveFibre
import FiveJames

private
  open IsGroupHom
  module A = Adj (S₊∙ 4) 13
  module Z = Adj (S₊∙ 8) 13
  module L = C.K.LES
  module R = J.M.InDegree 13
  Loops = π'Gr 13 (Ω (S₊∙ 5))
  out = π'∘∙Hom 13 project

A₅ = π'Gr 14 (S₊∙ 5)
Fibre = π'Gr 13 J.Q.fib
read = compGroupHom out R.realize

private
  d = L.B→fib 12
  into = π'∘∙Hom 12 C.pointed-cover
  read₃ = π'∘∙Hom 13 F.read-three
  read₂ = π'∘∙Hom 13 J.read-word
  forget = J.Q.fib→A 13
  τ = toSuspPointed (S₊∙ 8)

  abstract
    lift₂ : (x : fst Loops) → isInIm read₂ (pos 2 ℤ[ Loops ]· x)
    lift₂ x = PT.rec PT.squash₁ (λ { (v , p) → PT.map (λ { (w , q) → w ,
      agrees w ∙ cong (fst read₃) q ∙ homPresℤ· read₃ v (pos 2)
        ∙ cong (pos 2 ℤ[ Loops ]·_) p })
      (L.Ker-B→fib⊂Im-A→B 12 (pos 2 ℤ[ π'Gr 13 F.three ]· v) (obstruction v)) })
      (post-surjective 13 F.read-three (isConnectedFunSubtr 15 1 _ F.read-three-connected) x)
      where
      agrees : (w : π' 14 J.stage) → fst read₂ w ≡ fst read₃ (fst (L.A→B 13) w)
      agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
        (cong (_∘∙ f) (sym N.read-agrees) ∙ ∘∙-assoc F.read-three N.include f)
      obstruction : (v : π' 14 F.three) → isInKer d (pos 2 ℤ[ π'Gr 13 F.three ]· v)
      obstruction v = homPresℤ· d v (pos 2) ∙ PT.rec (ST.squash₂ _ _) (λ { (w , q) →
        cong (pos 2 ℤ[ π'Gr 12 L.fib ]·_) (sym q)
        ∙ sym (homPresℤ· into w (pos 2))
        ∙ cong (fst into) (Chart.period 1 (π'Gr 12 (S₊∙ 11)) (second-stem 7) w)
        ∙ pres1 (snd into) }) (post-surjective 12 C.pointed-cover C.pointed-cover-connected (fst d v))

    collapse-null : (h : FiveFibre.James) → FiveFibre.Agreement h →
      (x : fst Loops) (v : π' 14 J.stage) → fst read₂ v ≡ pos 2 ℤ[ Loops ]· x →
      isInKer (J.Q.A→B 13) v
    collapse-null h p x v e = post-injective 13 τ (isConnectedσ 7 {A = S₊∙ 8} (sphereConnected 8)) _
      (triangle v ∙ cong (fst post) e ∙ homPresℤ· post x (pos 2) ∙ twice (fst post x))
      where
      post : GroupHom Loops (π'Gr 13 (Ω (S₊∙ 9)))
      post = π'∘∙Hom 13 h
      triangle : (w : π' 14 J.stage) →
        fst (π'∘∙Hom 13 τ) (fst (J.Q.A→B 13) w) ≡ fst post (fst read₂ w)
      triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
        (sym (∘∙-assoc τ J.collapse f) ∙ cong (_∘∙ f) (sym p) ∙ ∘∙-assoc h J.read-word f)
      twice : (w : π' 14 (Ω (S₊∙ 9))) → pos 2 ℤ[ π'Gr 13 (Ω (S₊∙ 9)) ]· w ≡ 1π' 14
      twice w = sym (Iso.ret (fst Z.adj) _)
        ∙ cong (fst Z.down) (homPresℤ· Z.up w (pos 2)
          ∙ Chart.period 1 (π'Gr 14 (S₊∙ 9)) (sixth-stem 1) (fst Z.up w))
        ∙ pres1 (snd Z.down)

    agrees : (w : fst Fibre) → fst read w ≡ fst A.up (fst read₂ (fst forget w))
    agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong (fst A.up) (cong ∣_∣₂
      (cong (J.M.read ∘∙_) (cong (_∘∙ f) (ΣPathP (refl , lUnit (snd project)))
        ∙ ∘∙-assoc J.identity (fst , refl) f) ∙ sym (∘∙-assoc J.M.read J.identity ((fst , refl) ∘∙ f))))

abstract
  double-lifts : (x : fst A₅) → isInIm read (pos 2 ℤ[ A₅ ]· x)
  double-lifts x = PT.rec PT.squash₁ (λ { (h , p) → PT.rec PT.squash₁ (λ { (v , e) →
    PT.map (λ { (w , t) → w , agrees w ∙ cong (fst A.up) (cong (fst read₂) t ∙ e)
      ∙ homPresℤ· A.up y (pos 2) ∙ cong (pos 2 ℤ[ A₅ ]·_) (Iso.sec (fst A.adj) x) })
      (J.Q.Ker-A→B⊂Im-fib→A 13 v (collapse-null h p y v e)) }) (lift₂ y) })
    FiveJames.extension
    where
    y : fst Loops
    y = fst A.down x

-- The generator ν₁₁ of the relative spherical axis has a triple
-- which is realized by a relation, not merely by a lift.  Start
-- with the attaching map in dimension 11 and compose it with ν₁₁.
open import StemSeven.JamesExplicitThree using (degree-three)
import StableStems.Third as Third
open import StableStems.TwoValues using (module Cyclic)

H = π'Gr 13 B.C
q = B.L.A→B 13
sphere = π'∘∙Hom 13 Cover.spherical-cover
ν₁₁ = Third.generator 6
z = fst sphere ∣ ν₁₁ ∣₂

private
  module Basis (V : Group ℓ-zero) (e : GroupEquiv V ℤGroup)
    (b : fst V) (norm : fst (fst e) b ≡ pos 1) where
    abstract
      coordinate : (v : fst V) → v ≡ fst (fst e) v ℤ[ V ]· b
      coordinate v = sym (retEq (fst e) v)
        ∙ cong (invEq (fst e)) (sym (rUnitℤ·ℤ k)
          ∙ cong (k ℤ[ ℤGroup ]·_) (sym norm)
          ∙ sym (homPresℤ· (GroupEquiv→GroupHom e) b k))
        ∙ retEq (fst e) (k ℤ[ V ]· b)
        where
        k : ℤ
        k = fst (fst e) v

  pre = Pre.With.At.by (Third.generator 5)

  abstract
    over : (v : fst G) → fst number v ≡ pos 3 →
      fst q (fst (pre J.Q.fib) v) ≡ pos 3 ℤ[ H ]· z
    over v p = natural v ∙ cong (fst (pre B.C)) (Basis.coordinate U degree u normalized (fst axis v))
      ∙ homPresℤ· (pre B.C) u (fst number v)
      ∙ cong (λ j → j ℤ[ H ]· z) p
      where
      natural : (t : fst G) → fst q (fst (pre J.Q.fib) t) ≡ fst (pre B.C) (fst axis t)
      natural = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ∣_∣₂ (sym (∘∙-assoc B.quote-bottom f ν₁₁))

    killed : (v : fst G) → isInKer word v → isInKer read (fst (pre J.Q.fib) v)
    killed v p = natural v ∙ cong (fst after) p ∙ pres1 (snd after)
      where
      after : GroupHom (π'Gr 11 (S₊∙ 5)) A₅
      after = Pre.With.At.by ν₁₁ (S₊∙ 5)
      adj : (S₊∙ 11 →∙ J.Q.fib) → S₊∙ 12 →∙ S₊∙ 5
      adj f = botᵣ {A = S₊∙ 4} 11 (J.M.read ∘∙ (project ∘∙ f))
      eq : (f : S₊∙ 11 →∙ J.Q.fib) (b : S₊ 15) →
        fst (botᵣ {A = S₊∙ 4} 14 (J.M.read ∘∙ (project ∘∙ (f ∘∙ ν₁₁)))) b ≡
        fst (adj f ∘∙ Pre.With.straight ν₁₁) b
      eq f north = refl
      eq f south = refl
      eq f (merid t j) = refl
      natural : (t : fst G) → fst read (fst (pre J.Q.fib) t) ≡ fst after (fst word t)
      natural = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
        (ΣPathP (funExt (eq f) , rUnit refl) ∙ cong (adj f ∘∙_) (Pre.With.to-normal ν₁₁))

abstract
  triple-relation : PT.∥ Σ[ v ∈ fst Fibre ] (fst q v ≡ pos 3 ℤ[ H ]· z) × isInKer read v ∥₁
  triple-relation = PT.map (λ { (v , p , t) → fst (pre J.Q.fib) v , over v p , killed v t }) degree-three

-- Modulo the bottom, three residues suffice on the spherical part.
-- The input x is allowed to be nonspherical as long as it can be
-- replaced by a spherical class with the same reading.
open import RelativeThree using (module At)
open import StemThree.FiniteFamilyBound using (ImageBound; image-via)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.TorsionTransfer using (module Torsion)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import TenthDescent using (to-nine)
open import TenthImage using (times-five)
import TenthSuspensions as E

module Residues = At q read z

private
  module ThirdChart = Cyclic 22 (Third.third-stem 6) ∣ ν₁₁ ∣₂ (Third.third-stem-at-one 6)
  module X = GroupStr (snd Fibre)
  module Y = GroupStr (snd H)
  module V = GroupStr (snd A₅)

abstract
  spherical-reduction : (x : fst Fibre) → isInIm sphere (fst q x) →
    PT.∥ Σ[ v ∈ Residues.Residue ] Residues.value v ≡ fst read x ∥₁
  spherical-reduction x hit = PT.rec PT.squash₁ (λ { (r , p , t) →
    PT.map (λ { (b , e) → Residues.Relation.reduce r p t (ThirdChart.coefficient b) x
      (sym e ∙ cong (fst sphere) (ThirdChart.expand b)
        ∙ homPresℤ· sphere ∣ ν₁₁ ∣₂ (pos (ThirdChart.coefficient b))) }) hit }) triple-relation

-- The fibre boundary is a free correction, since a boundary has
-- trivial projection to J₂. Only the image of q has to be covered.
boundary = J.Q.B→fib 13
CoverModuloBoundary : Type₀
CoverModuloBoundary = (x : fst Fibre) →
  PT.∥ Σ[ b ∈ π' 15 (S₊∙ 8) ] isInIm sphere (fst q (x X.· fst boundary b)) ∥₁

private
  abstract
    read-boundary : (b : π' 15 (S₊∙ 8)) → isInKer read (fst boundary b)
    read-boundary b = agrees (fst boundary b)
      ∙ cong (fst A.up) (cong (fst read₂) (J.Q.Im-B→fib⊂Ker-fib→A 13 _ PT.∣ b , refl ∣₁)
        ∙ pres1 (snd read₂)) ∙ pres1 (snd A.up)

abstract
  reduce : CoverModuloBoundary → (x : fst Fibre) →
    PT.∥ Σ[ v ∈ Residues.Residue ] Residues.value v ≡ fst read x ∥₁
  reduce cover x = PT.rec PT.squash₁ (λ { (b , hit) → PT.map (λ { (w , e) →
    w , e ∙ pres· (snd read) x _ ∙ cong (fst read x V.·_) (read-boundary b) ∙ V.·IdR _ })
    (spherical-reduction (x X.· fst boundary b) hit) }) (cover x)

four = Torsion.scale (E.A 9) (π'-comm 17 {A = S₊∙ 9}) 4
output = compGroupHom to-nine four
scaled = compGroupHom read output
module Scaled = At q scaled z

Bottom : Type₀
Bottom = (x : fst Fibre) → isInKer q x → isInKer scaled x

abstract
  transfer : ∀ {k} → ImageBound k (fst scaled) → ImageBound k (times-five 8)
  transfer = image-via (times-five 8) (fst scaled)
    (λ x → PT.map (λ { (v , t) → v , cong (fst output) t
      ∙ cong (fst four) (homPresℤ· to-nine x (pos 2))
      ∙ sym (multiply (E.A 9) (fst to-nine x) 4 2) }) (double-lifts x))

  bound : CoverModuloBoundary → Bottom → ImageBound 3 (times-five 8)
  bound cover bottom = transfer (image-via (fst scaled) Scaled.value
    (λ x → PT.map (λ { (v , t) → v , cong (fst output) t }) (reduce cover x))
    (Scaled.bound bottom))

-- Remove the spherical axis.  Its cofiber is 15-connected in
-- Cubical's convention, so its π₁₄ is the first possible group.
-- Blakers–Massey identifies the kernel exactly in this dimension.
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (isoToIsEquiv)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected using (isConnectedFun; isConnected; isConnectedCofib;
  isConnectedComp; isConnected→isConnectedFun; isEquiv→isConnected)
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.Group.LES using (module π'LES)

module Coaxis where
  private
    terminal : S₊ 11 → Unit
    terminal _ = tt
    module BM = BlakersMassey□ terminal (fst Cover.spherical-cover) 11 13
      (isConnected→isConnectedFun 12 (sphereConnected 11)) Cover.cover-connected
    base = snd Cover.spherical-cover

  D : Pointed₀
  D = P.cofib∙ (fst Cover.spherical-cover)
  private
    inc : typ B.C → typ D
    inc = P.inr
    null : (x : S₊ 11) → inc (fst Cover.spherical-cover x) ≡ pt D
    null x = sym (P.push x)
  quotient : B.C →∙ D
  quotient = inc , sym (cong inc base) ∙ null (pt (S₊∙ 11))
  module T = π'LES quotient
  proj = T.A→B 13

  abstract
    connected : isConnected 15 (typ D)
    connected = isConnectedCofib 13 {f = fst Cover.spherical-cover} Cover.cover-connected

  private
    swap : Iso (Σ (Unit × typ B.C) BM.PushoutPath×) (typ T.fib)
    Iso.fun swap ((tt , x) , p) = x , sym p
    Iso.inv swap (x , p) = (tt , x) , sym p
    Iso.sec swap _ = refl
    Iso.ret swap _ = refl

    -- The base path of the spherical cover is not definitionally
    -- reflexivity. Transport the nullhomotopy along that path.
    liftSphere : S₊∙ 11 →∙ T.fib
    fst liftSphere = Iso.fun swap ∘ BM.toPullback
    snd liftSphere = ΣPathP (base , toPathP
      (subst-path (null (pt (S₊∙ 11))) {e = base}))
      where
      subst-path : {x : typ B.C} → (p : inc x ≡ pt D) →
        {y : typ B.C} → {e : x ≡ y} →
        subst (λ v → inc v ≡ pt D) e p ≡ sym (cong inc e) ∙ p
      subst-path {x} p {y} {e} = J (λ y e →
          subst (λ v → inc v ≡ pt D) e p ≡ sym (cong inc e) ∙ p)
        (substRefl {B = λ v → inc v ≡ pt D} p ∙ lUnit p) e

    intoFibre = π'∘∙Hom 13 liftSphere

    abstract
      onto : isSurjective intoFibre
      onto = post-surjective 13 liftSphere (isConnectedComp _ _ 15
        (isEquiv→isConnected _ (isoToIsEquiv swap) 15)
        (isConnectedFunSubtr 15 9 _ BM.isConnected-toPullback))

      triangle : (x : π' 14 (S₊∙ 11)) → fst (T.fib→A 13) (fst intoFibre x) ≡ fst sphere x
      triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ∣_∣₂ (sym (∘∙-assoc (fst , refl) liftSphere f)
          ∙ cong (_∘∙ f) (ΣPathP (refl , sym (rUnit base))))

  coordinate = compGroupHom q proj
  correction = compGroupHom boundary coordinate

  abstract
    kernel : (x : fst H) → isInKer proj x → isInIm sphere x
    kernel x p = PT.rec PT.squash₁ (λ { (v , t) → PT.map (λ { (a , e) →
      a , sym (triangle a) ∙ cong (fst (T.fib→A 13)) e ∙ t }) (onto v) })
      (T.Ker-A→B⊂Im-fib→A 13 x p)

    cover : isSurjective correction → CoverModuloBoundary
    cover sur x = PT.map (λ { (b , p) → b , kernel _
      (pres· (snd coordinate) x (fst boundary b)
        ∙ cong (fst coordinate x W.·_) p ∙ W.·InvR _) })
      (sur (W.inv (fst coordinate x)))
      where
      module W = GroupStr (snd (π'Gr 13 D))

    estimate : isSurjective correction → Bottom → ImageBound 3 (times-five 8)
    estimate sur = bound (cover sur)

-- It suffices to check a single spherical map on the remaining
-- quotient, for example the projected boundary of the octonionic
-- Hopf map. No choice of a generator for π₁₄(D) is required.
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
import BS3OctonionicProjection as Oct

module LastCell where
  open Coaxis using (D; correction)

  Primitive : π' 15 (S₊∙ 8) → Type₀
  Primitive b = PT.∥ Σ[ c ∈ (S₊∙ 14 →∙ D) ]
    (∣ c ∣₂ ≡ fst correction b) × isConnectedFun 15 (fst c) ∥₁

  abstract
    onto : (b : π' 15 (S₊∙ 8)) → Primitive b → isSurjective correction
    onto b witness y = PT.rec PT.squash₁ (λ { (c , p , conn) →
      PT.map (λ { (x , e) → factor c p x .fst , factor c p x .snd ∙ e })
        (post-surjective 13 c conn y) }) witness
      where
      factor : (c : S₊∙ 14 →∙ D) → ∣ c ∣₂ ≡ fst correction b →
        (x : π' 14 (S₊∙ 14)) →
        Σ[ a ∈ π' 15 (S₊∙ 8) ] fst correction a ≡ fst (π'∘∙Hom 13 c) x
      factor c p x = let
        k , e = πₙ'Sⁿ-gen-by-idfun 13 x
        h = π'∘∙Hom 13 c
        in k ℤ[ π'Gr 14 (S₊∙ 8) ]· b ,
           homPresℤ· correction b k
           ∙ cong (k ℤ[ π'Gr 13 D ]·_) (sym p ∙ sym (cong ∣_∣₂ (∘∙-idˡ c)))
           ∙ sym (homPresℤ· h ∣ idfun∙ (S₊∙ 14) ∣₂ k)
           ∙ cong (fst h) (sym e)

    estimate : Primitive ∣ Oct.projection ∣₂ → Bottom → ImageBound 3 (times-five 8)
    estimate p = Coaxis.estimate (onto ∣ Oct.projection ∣₂ p)
