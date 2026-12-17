{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module JamesBottom where

-- The word reversal has opposite signs on the two successive
-- relative quotients. The second sign saves the missing degree of
-- Blakers–Massey at π₁₄, up to doubling the image of the word.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.Equiv.HalfAdjoint using (congIso)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; cong-∙)
open import Cubical.Data.Nat using (+-comm; ℕ; ·-comm)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_; ΣPathP; Σ-cong-equiv-snd)
open import Cubical.HITs.Sn using (S₊; S₊∙; σS; σ-invSphere; invSphere'≡; sphereConnected; ptSn)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import StemSeven.JamesReading as J
import StemSeven.JamesBottomCollapse as B
open import StemSeven.JamesBottomConnectivity
  using (bottom-connected; stage-quotient; stage-base; stage-quotient-on-stage)
import StemSeven.JamesTop as Top
open import StemSeven.JamesReversal using (reversal)
open import JamesMixed using (reflect; balanced; module Cone; module Mixed; module Gap)

private
  module First = Cone stage-base
  module Second = Cone (fst J.bottom)
  Y = typ J.Q.fib
  F = typ B.L.fib
  K = typ (Ω (S₊∙ 8))

  -- In this orientation the collapsed bottom is north.
  coords : First.fibre ≃ Y
  coords = Σ-cong-equiv-snd λ x → compEquiv (isoToEquiv (congIso stage-quotient))
    (compPathlEquiv (sym (stage-quotient-on-stage x)))

  letter : S₊ 4 → K → Y
  letter x p = P.inr x , p

  abstract
    on-action : (x : S₊ 4) (p : typ (Ω First.C)) →
      fst coords (First.act x p) ≡ letter x (cong (Iso.fun stage-quotient) p)
    on-action x p = cong (letter x) (sym (lUnit _)
      ∙ cong-∙ (Iso.fun stage-quotient) (sym (P.push x)) p ∙ sym (lUnit _))

    constant : {Z : Type₀} (h : Y → Z) →
      ((x : S₊ 4) (p : K) → h (letter x p) ≡ h (letter north p)) →
      (u v : Y) → h u ≡ h v
    constant h rule u v = cong h (sym (secEq coords u))
      ∙ First.constant (h ∘ fst coords)
        (λ x p → cong h (on-action x p) ∙ rule x _ ∙ cong h (sym (on-action north p)))
        (invEq coords u) (invEq coords v)
      ∙ cong h (secEq coords v)

  swap : S₊ 8 → S₊ 8
  swap north = south
  swap south = north
  swap (merid x i) = merid x (~ i)
  poles : (u : typ J.stage) → fst J.collapse u ≡ swap (fst Top.collapse u)
  poles (P.inl _) = refl
  poles (P.inr _) = refl
  poles (P.push j i) = refl

  module Word = J.J₂.LoopComparison 4 (sphereConnected 4)
    (isConnectedSubtr 2 3 (subst (λ n → isConnected n (S₊ 4)) (+-comm 2 3) (sphereConnected 4)))

  module Reflection (rev : Top.Reversal) where
    r = fst (fst rev)
    letters = snd (snd rev)
    abstract
      preservation : (y : typ J.stage) → fst J.collapse (r y) ≡ fst J.collapse y
      preservation y = poles (r y) ∙ cong swap (cong (λ u → fst u y) (fst (snd rev))) ∙ sym (poles y)

    ρ : Y → Y
    ρ (y , p) = r y , preservation y ∙ p

    Face = (x : S₊ 4) → ρ (fst J.bottom x) ≡ fst J.bottom (reflect x)

    abstract
      -- Lift the prescribed reflection along the word comparison.
      -- The choice of homotopy on the top sphere is invisible on S⁴.
      face : T.∥ Face ∥₁
      face = T.rec T.squash₁ upgrade (Dim.sphere 4 paths λ x →
        isConnectedPath 5 (isConnectedSubtr 6 6 (J.M.read-connected _)) _ _)
        where
        L : S₊ 4 → typ J.stage
        L x = P.inr (reflect x)
        eq : (x : S₊ 4) → fst J.M.read (r (P.inr x)) ≡ fst J.M.read (L x)
        eq x = letters (P.inr x) ∙ cong sym (Word.bottom-is-suspension-unit x)
          ∙ sym (σ-invSphere 3 x) ∙ cong σS (sym (invSphere'≡ x))
          ∙ sym (Word.bottom-is-suspension-unit (reflect x))
        paths : S₊ 4 → Type₀
        paths x = Path (Σ[ y ∈ typ J.stage ] fst J.M.read y ≡ fst J.M.read (L x))
          (r (P.inr x) , eq x) (L x , refl)
        upgrade : ((x : S₊ 4) → paths x) → T.∥ Face ∥₁
        upgrade m = T.map (λ d x → ΣPathP (cong fst (m x) , d x))
          (Dim.sphere 4 square (λ x → isConnectedPathP 5
            (isConnectedPath 6 (isConnectedSubtr 7 2 (sphereConnected 8)) _ _) _ _))
          where
          square : S₊ 4 → Type₀
          square x = PathP (λ i → fst J.collapse (fst (m x i)) ≡ north)
            (snd (ρ (fst J.bottom x))) refl

    module Given (p : Face) where
      module M = Mixed (fst J.bottom) bottom-connected ρ p

      private
        act : Y → K → Y
        act (y , q) t = y , q ∙ t

        abstract
          square : (x : S₊ 4) (t : K) → ρ (letter x t) ≡ letter (reflect x) t
          square x t = cong {B = λ _ → Y} (r (P.inr x) ,_) (cong (_∙ t) (rUnit (preservation (P.inr x))))
            ∙ cong (λ z → act z t) (p x) ∙ cong (letter (reflect x)) (sym (lUnit t))

          sum-constant : (x : S₊ 4) (t : K) → M.sum (letter x t) ≡ M.sum (letter north t)
          sum-constant x t = cong (_∙ h x) (cong (fst M.S.unit ∘ Second.q) (square x t))
            ∙ balanced {M.S.Z} h x
            ∙ cong (_∙ h north) (cong (fst M.S.unit ∘ Second.q) (sym (square north t)))
            where
            h : S₊ 4 → typ (Ω (Ω M.S.Z))
            h z = fst M.S.unit (Second.q (letter z t))

      abstract
        negative : T.∥ M.Negative ∥₁
        negative = M.negative (constant M.sum sum-constant)

  module Final = Gap (fst B.bottom-comparison) B.bottom-comparison-connected

open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom; -Π)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; botᵣ)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.JamesInteger using (project)
open import StemSeven.Signs using (module At)

private
  open IsGroupHom
  module R = J.M.InDegree 13
  G₅ = π'Gr 14 (S₊∙ 5)
  module Five = GroupStr (snd G₅)
  E = suspMapπ'Hom {A = S₊∙ 4} 13
  word = compGroupHom (π'∘∙Hom 13 project) R.realize
  include = B.L.fib→A 13
  read = compGroupHom include word
  low = π'∘∙Hom 13 B.bottom-comparison

  abstract
    reads-bottom : (x : π' 14 (S₊∙ 4)) → fst read (fst low x) ≡ fst E x
    reads-bottom x = cong (fst R.realize) (agree x) ∙ R.realize-bottom x
      where
      agree : (v : π' 14 (S₊∙ 4)) → fst (π'∘∙Hom 13 project) (fst include (fst low v))
        ≡ fst (J.M.Q.A→B 13) v
      agree = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂
        (cong (project ∘∙_) (sym (∘∙-assoc (fst , refl) B.bottom-comparison g)
          ∙ cong (_∘∙ g) (ΣPathP (refl , sym (rUnit refl))))
          ∙ sym (∘∙-assoc project J.bottom g)
          ∙ cong (_∘∙ g) (ΣPathP (refl , sym (lUnit _))))

  module Compare (rev : Top.Reversal) (p : Reflection.Face rev) where
    open Reflection rev
    open Given p
    post = π'∘∙Hom 13 M.reversed

    private
      adj : (S₊∙ 14 →∙ B.L.fib) → S₊∙ 15 →∙ S₊∙ 5
      adj f = botᵣ {A = S₊∙ 4} 14 (J.M.read ∘∙ (project ∘∙ ((fst , refl) ∘∙ f)))

      inverse : (f : S₊∙ 14 →∙ B.L.fib) → adj (M.reversed ∘∙ f) ≡ -Π (adj f)
      inverse f k .fst north = north
      inverse f k .fst south = north
      inverse f k .fst (merid a i) = (letters (fst (fst (fst f a))) ∙ cong sym (sym
        (cong-∙ (fst (adj f)) (merid a) (sym (merid (ptSn 14)))
          ∙ cong (fst J.M.read (fst (fst (fst f a))) ∙_)
            (cong sym (snd (J.M.read ∘∙ (project ∘∙ ((fst , refl) ∘∙ f)))))
          ∙ sym (rUnit _)))) k i
      inverse f k .snd = refl

      abstract
        reverses : (x : π' 14 B.L.fib) → fst read (fst post x) ≡ Five.inv (fst read x)
        reverses = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂ (inverse f)

        fixed : T.∥ ((y : F) → fst Final.test (M.reverse-fibre y) ≡ fst Final.test y) ∥₁
        fixed = T.rec T.squash₁ (λ n → M.Read.positive n Final.A Final.depth Final.size
          (fst Final.test) Final.on-bottom) negative

    abstract
      twice : (x : π' 14 B.L.fib) → isInIm E (pos 2 ℤ[ G₅ ]· fst read x)
      twice x = T.rec T.squash₁ (λ d → T.map (λ { (v , e) → v ,
        sym (reads-bottom v) ∙ cong (fst read) e
        ∙ pres· (snd read) _ _
        ∙ cong (fst read x Five.·_) (presinv (snd read) _
          ∙ cong Five.inv (reverses x) ∙ GroupTheory.invInv G₅ _)
        ∙ sym (At.double G₅ _) }) (Final.difference-lifts M.reversed d x)) fixed

  abstract
    doubles : (x : π' 14 B.L.fib) → isInIm E (pos 2 ℤ[ G₅ ]· fst read x)
    doubles x = T.rec T.squash₁ (λ r → T.rec T.squash₁
      (λ p → Compare.twice r p x) (Reflection.face r)) reversal

import FiveImage as High
import TenthImage as Image
import TenthSuspensions as Spheres
open import TenthDescent using (to-nine)
open import StemThree.TwoPrimaryReadout using (multiply)

abstract
  -- Although the bottom comparison is only 14-connected, the word
  -- sends twice any class with vanishing quotient back to a suspension.
  double-lifts : (x : fst High.Fibre) → isInKer High.q x →
    isInIm Image.E₄ (pos 2 ℤ[ High.A₅ ]· fst High.read x)
  double-lifts x p = T.rec T.squash₁ (λ { (v , e) →
    T.map (λ { (w , t) → w , t ∙ cong (pos 2 ℤ[ G₅ ]·_) (cong (fst word) e) })
      (doubles v) }) (B.L.Ker-A→B⊂Im-fib→A 13 x p)

  bottom : ((x : fst (Spheres.A 4)) → Image.times-four 2 x ≡ 1π' 19) → High.Bottom
  bottom period x p = T.rec (ST.squash₂ _ _) (λ { (v , e) →
    multiply (Spheres.A 9) (fst to-nine (fst High.read x)) 2 2
      ∙ cong (pos 2 ℤ[ Spheres.A 9 ]·_) (sym (homPresℤ· to-nine (fst High.read x) (pos 2))
          ∙ cong (fst to-nine) (sym e)) ∙ period v }) (double-lifts x p)

-- The first conclusion was obtained without counting the spherical
-- or the octonionic axes. Bringing those in now gives a third multiple,
-- and hence removes the factor of two by Bézout.
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Homotopy.Group.Base using (π'-comm)
open import Cubical.Homotopy.Group.SuspensionMap using (bot□)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.HITs.Susp using (toSuspPointed)
open import Cubical.Algebra.Group.ZAction using (rUnitℤ·)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import StemSeven.TorsionTransfer using (module Torsion)
open import SevenFibreHopf using (module Adj)
import FiveFibre
import FiveJames
import FiveComparison
import DivisibleImage
import JamesBoundary

private
  module X = GroupStr (snd High.Fibre)
  module H = GroupStr (snd High.H)
  module G₄ = GroupStr (snd (Spheres.A 4))
  triple = Torsion.scale G₅ (π'-comm 13 {A = S₊∙ 5}) 3

  abstract
    remove : (v : fst High.Fibre) (n : ℕ) →
      fst High.q v ≡ High.Residues.power n →
      T.∥ Σ[ w ∈ fst High.Fibre ] isInKer High.q w ×
        (fst word w ≡ pos 3 ℤ[ G₅ ]· fst word v) ∥₁
    remove v n above = T.map (λ { (r , p , t) →
      let u = pos 3 ℤ[ High.Fibre ]· v
          z = pos n ℤ[ High.Fibre ]· r
          same = homPresℤ· High.q v (pos 3)
            ∙ cong (pos 3 ℤ[ High.H ]·_) above
            ∙ sym (multiply High.H High.z 3 n)
            ∙ cong (λ j → pos j ℤ[ High.H ]· High.z) (·-comm 3 n)
            ∙ multiply High.H High.z n 3
            ∙ cong (pos n ℤ[ High.H ]·_) (sym p) ∙ sym (homPresℤ· High.q r (pos n))
      in (u X.· X.inv z) ,
        (pres· (snd High.q) _ _ ∙ cong (fst High.q u H.·_)
          (presinv (snd High.q) _ ∙ cong H.inv (sym same)) ∙ H.·InvR _) ,
        (pres· (snd word) _ _ ∙ cong (fst word u Five.·_)
          (presinv (snd word) _ ∙ cong Five.inv
            (homPresℤ· word r (pos n) ∙ cong (pos n ℤ[ G₅ ]·_) t ∙ rUnitℤ· G₅ (pos n))
          ∙ GroupTheory.inv1g G₅) ∙ Five.·IdR _ ∙ homPresℤ· word v (pos 3)) })
      High.triple-relation

    six : (v : fst High.Fibre) → isInIm E (pos 6 ℤ[ G₅ ]· fst word v)
    six v = T.rec T.squash₁ (λ { ((i , x , p) , s) → T.rec T.squash₁ (λ { (w , e , a) →
      T.map (λ { (z , d) → z , d ∙ cong (pos 2 ℤ[ G₅ ]·_)
        (a ∙ cong (pos 3 ℤ[ G₅ ]·_) s) ∙ sym (multiply G₅ (fst word v) 2 3) })
        (double-lifts w e) }) (remove x (fst i) p) })
      (High.reduce JamesBoundary.cover-modulo-boundary v)

abstract
  twelve-lifts : (v : fst High.A₅) → isInIm E (pos 12 ℤ[ G₅ ]· v)
  twelve-lifts v = T.rec T.squash₁ (λ { (x , e) → T.map
    (λ { (z , p) → z , p ∙ cong (pos 6 ℤ[ G₅ ]·_) e ∙ sym (multiply G₅ v 6 2) })
    (six x) }) (High.double-lifts v)

private
  module Lifts (h : FiveFibre.James) (p : FiveFibre.Agreement h) where
    module A = Adj (S₊∙ 4) 13
    module F₁ = FiveFibre.On h p
    module F₂ = FiveComparison.On h p
    module L = π'LES h
    module P₂ = π'LES F₁.j
    d = P₂.B→fib 12
    i = P₂.A→B 13
    j = L.fib→A 13
    read-first = compGroupHom j A.up
    module Q = DivisibleImage.Exact i d (P₂.Ker-B→fib⊂Im-A→B 12)
      (Image.With.boundary-onto h p) (F₁.halves F₂.comparison)
    module V = GroupStr (snd (π'Gr 13 L.fib))

    abstract
      triangle : (a : fst (Spheres.A 4)) → fst E a ≡ fst read-first (fst i a)
      triangle = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
        cong ∣_∣₂ (bot□ {A = S₊∙ 4} 13 u)
        ∙ cong (fst A.up) (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

module James (h : FiveFibre.James) (p : FiveFibre.Agreement h) where
  private
    open Lifts h p

    abstract
      combine : (a : fst (Spheres.A 4)) (v : π' 14 L.fib) →
        isInIm E (fst triple (fst read-first (fst i a V.· (pos 4 ℤ[ π'Gr 13 L.fib ]· v))))
      combine a v = T.map (λ { (b , e) → ((pos 3 ℤ[ Spheres.A 4 ]· a) G₄.· b) ,
        pres· (snd E) _ _ ∙ cong₂ Five._·_
          (homPresℤ· E a (pos 3) ∙ cong (fst triple) (triangle a))
          (e ∙ multiply G₅ (fst read-first v) 3 4
            ∙ cong (fst triple) (sym (homPresℤ· read-first v (pos 4))))
        ∙ sym (pres· (snd (compGroupHom read-first triple)) _ _) })
        (twelve-lifts (fst read-first v))

    read₂ : GroupHom High.Fibre (π'Gr 13 (Ω (S₊∙ 5)))
    read₂ = compGroupHom (π'∘∙Hom 13 project) (π'∘∙Hom 13 J.M.read)

    abstract
      hopf : (v : fst High.Fibre) → isInKer (L.A→B 13) (fst read₂ v)
      hopf v = agrees v ∙ cong (fst entry)
        (J.Q.Im-fib→A⊂Ker-A→B 13 _ T.∣ v , refl ∣₁) ∙ pres1 (snd entry)
        where
        entry : GroupHom (π'Gr 13 (S₊∙ 8)) (π'Gr 13 (Ω (S₊∙ 9)))
        entry = π'∘∙Hom 13 (toSuspPointed (S₊∙ 8))
        agrees : (w : fst High.Fibre) → fst (L.A→B 13) (fst read₂ w)
          ≡ fst entry (fst (J.Q.A→B 13) (fst (J.Q.fib→A 13) w))
        agrees = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ∣_∣₂
          (→∙Homogeneous≡ (isHomogeneousPath _ _)
            (funExt λ x → cong (λ a → fst a (fst (fst u x))) p))

  abstract
    triple-lifts : (x : π' 14 (Ω (S₊∙ 5))) → isInKer (L.A→B 13) x →
      isInIm E (pos 3 ℤ[ High.A₅ ]· fst A.up x)
    triple-lifts x e = T.rec T.squash₁ (λ { (v , t) → T.rec T.squash₁
      (λ { (a , y , s) → T.map (λ { (b , r) → b , r ∙ cong (fst triple)
        (cong (fst read-first) s ∙ cong (fst A.up) t) }) (combine a y) })
      (Q.At.decompose 2 v) }) (L.Ker-A→B⊂Im-fib→A 13 x e)

    triple-word : (v : fst High.Fibre) → isInIm E (pos 3 ℤ[ High.A₅ ]· fst word v)
    triple-word v = triple-lifts (fst read₂ v) (hopf v)

abstract
  -- With the word constraint the bottom is exact on the nose.
  desuspend : (x : fst High.Fibre) → isInKer High.q x → isInIm Image.E₄ (fst High.read x)
  desuspend x p = T.rec T.squash₁ (λ { (h , t) → T.map2 (λ { (a , e) (b , d) →
    a G₄.· G₄.inv b , pres· (snd E) _ _
      ∙ cong₂ Five._·_ e (presinv (snd E) _ ∙ cong Five.inv d)
      ∙ sym (Five.·Assoc _ _ _) ∙ cong (fst word x Five.·_) (Five.·InvR _) ∙ Five.·IdR _ })
    (James.triple-word h t x) (double-lifts x p) }) FiveJames.extension

  from-four : ((x : fst (Spheres.A 4)) → Image.times-four 4 x ≡ 1π' 19) → High.Bottom
  from-four period x p = T.rec (ST.squash₂ _ _) (λ { (v , e) →
    cong (pos 4 ℤ[ Spheres.A 9 ]·_) (cong (fst to-nine) (sym e)) ∙ period v }) (desuspend x p)

open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Data.Nat using () renaming (_·_ to _*_)
open import Cubical.HITs.SetQuotients using ([]surjective)
open import StemSeven.JamesResidual using (module Cokernel)
open import StemThree.FiniteFamilyBound
  using (ImageBound; Bound; image-via; precompose-surjection; image-surjection; isPropImageBound)
open import StemThree.GroupImageBound using (extension-from-lift)
import RelativeThree

-- The two James coordinates account for at most six cosets of E₄.
-- This statement is independent of every exponent or image test at S⁹.
module Quotient = Cokernel E (π'-comm 13 {A = S₊∙ 5})

private
  project₄ = Quotient.project
  module Q₄ = GroupStr (snd Quotient.Q)
  mod-bottom = compGroupHom High.read project₄
  module Residues = RelativeThree.At High.q mod-bottom High.z

  abstract
    word-cosets : ImageBound 3 (fst mod-bottom)
    word-cosets = image-via (fst mod-bottom) Residues.value
      (λ x → T.map (λ { (v , t) → v , cong (fst project₄) t })
        (High.reduce JamesBoundary.cover-modulo-boundary x))
      (Residues.bound λ x p → Quotient.kills _ (desuspend x p))

  module Count (h : FiveFibre.James) (p : FiveFibre.Agreement h) where
    open Lifts h p
    post = compGroupHom A.up project₄
    residual = compGroupHom j post

    abstract
      vanishes : (a : fst (Spheres.A 4)) → isInKer residual (fst i a)
      vanishes a = Quotient.kills _ T.∣ a , triangle a ∣₁

      reaches : (v : π' 14 L.fib) → isInIm mod-bottom (fst residual v)
      reaches v = T.rec T.squash₁ (λ { (a , y , e) → T.map (λ { (b , t) → b ,
        cong (fst project₄) (t ∙ sym (homPresℤ· (compGroupHom j A.up) y (pos 2)))
          ∙ sym (Q₄.·IdL _) ∙ cong (Q₄._· fst residual (pos 2 ℤ[ π'Gr 13 L.fib ]· y)) (sym (vanishes a))
          ∙ sym (pres· (snd residual) _ _) ∙ cong (fst residual) e })
        (High.double-lifts (fst A.up (fst j y))) }) (Q.At.decompose 1 v)

      bound : ImageBound 6 (fst project₄)
      bound = precompose-surjection (fst project₄) (fst A.up)
        (λ x → T.∣ Iso.inv (fst A.adj) x , Iso.sec (fst A.adj) x ∣₁)
        (extension-from-lift post (L.A→B 13) {m = 2} {n = 3} (fst j)
          (Image.With.two h p) (L.Ker-A→B⊂Im-fib→A 13)
          (image-via (fst residual) (fst mod-bottom) reaches word-cosets))

abstract
  six-lifts : (v : fst High.A₅) → isInIm Image.E₄ (pos 6 ℤ[ High.A₅ ]· v)
  six-lifts v = T.rec T.squash₁ (λ { (h , p) → T.rec T.squash₁
    (λ { (x , e) → T.map (λ { (z , s) → z , s ∙ cong (fst triple) e
      ∙ sym (multiply G₅ v 3 2) }) (James.triple-word h p x) })
    (High.double-lifts v) }) FiveJames.extension

  six-cosets : ImageBound 6 (fst Quotient.project)
  six-cosets = T.rec (isPropImageBound 6 (fst project₄))
    (λ { (h , p) → Count.bound h p }) FiveJames.extension

  cokernel-bound : Bound 6 (fst Quotient.Q)
  cokernel-bound = image-surjection (fst project₄) []surjective six-cosets

  -- This can be used after further suspensions or after taking
  -- any quotient of the image.
  descend : {Y : Group₀} (f : GroupHom High.A₅ Y) (k : ℕ) →
    ImageBound k (fst (compGroupHom Image.E₄ f)) → ImageBound (6 * k) (fst f)
  descend f k small = extension-from-lift f project₄ {m = 6} {n = k} (fst E)
    six-cosets Quotient.kernel small

  to-nine-bound : (k : ℕ) → ImageBound k (fst Image.from-four) →
    ImageBound (6 * k) (fst to-nine)
  to-nine-bound = descend to-nine
