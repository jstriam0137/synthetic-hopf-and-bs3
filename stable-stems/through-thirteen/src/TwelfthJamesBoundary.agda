{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwelfthJamesBoundary where

module Rank where
  -- A suspension f takes 128 classes to at most 16 values. If an
  -- eight-element boundary group covers the kernel after an injective
  -- comparison g, its boundary map must be injective.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective; invIso)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.Fin.Properties using (pigeonhole; discreteFin)
  open import Cubical.Data.Sigma using (Σ≡Prop)
  open import Cubical.Relation.Nullary using (¬_; yes; no)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.Morphisms using
    (GroupHom; isInIm; isInKer; isInjective; isMono; isSurjective; IsGroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
  open import Cubical.Algebra.Group.Subgroup using (imGroup)
  open import StemThree.FiniteFamilyBound using (Bound; ImageBound; image-via; source-bound)
  open import StemThree.GroupImageBound using (extension; kernel-read)
  open import StemThree.BoundTransfers using (isomorphism-bound; fin-bound; image-precompose)
  open import CyclicKernel using (halve; module TwoCosets)
  open IsGroupHom

  module Full {A B D K : Group₀}
    (f : GroupHom A B) (g : GroupHom A K) (δ : GroupHom D K)
    (size : Iso (fst A) (Fin 128)) (eight : Iso (fst D) (Fin 8))
    (small : Bound 32 (fst B)) (a : fst B) (outside : ¬ isInIm f a)
    (mono : isMono g)
    (cover : (x : fst A) → isInKer f x → isInIm δ (fst g x)) where

    private
      module V = GroupStr (snd D)
      module Cut = TwoCosets f a
      Img = imGroup δ

      project : GroupHom D Img
      fst project x = fst δ x , T.∣ x , refl ∣₁
      snd project = makeIsGroupHom λ x y → Σ≡Prop (λ _ → T.squash₁) (pres· (snd δ) x y)

      onto : isSurjective project
      onto (y , p) = T.map (λ { (v , t) → v , Σ≡Prop (λ _ → T.squash₁) t }) p

      abstract
        large : ¬ ImageBound 64 (fst g)
        large b = T.rec Empty.isProp⊥ (λ { (c , controls) →
          let (i , j , different , e) = pigeonhole {m = 64} {n = 128} (63 , refl) c
          in different (isoFunInjective (invIso size) i j (mono (controls i j e))) })
          (b 128 (Iso.inv size))

        impossible : (x : fst D) → isInKer δ x → ¬ (x ≡ V.1g) → Empty.⊥
        impossible x p nz = large (extension g f {m = 16} {n = 4} (Cut.cancel outside 16 small)
          (image-via (kernel-read g f) (fst δ) (λ { (v , q) → cover v q })
            (image-precompose (λ (z : fst Img) → fst z) (fst project)
              (source-bound fst (halve project onto x (Σ≡Prop (λ _ → T.squash₁) p) nz 4
                (isomorphism-bound (invIso eight) (fin-bound 8)))))))

    abstract
      injective : isInjective δ
      injective x p with discreteFin (Iso.fun eight x) (Iso.fun eight V.1g)
      ... | yes e = isoFunInjective eight _ _ e
      ... | no n = Empty.rec (impossible x p (λ e → n (cong (Iso.fun eight) e)))

module Coordinates where
  -- The binary part of π₁₅(S⁴) has 128 elements. It embeds in
  -- the James fibre since the comparison kernel is 2-divisible.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective; compIso; idIso)
  open import Cubical.Foundations.Equiv using (equivToIso)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (prodIso; ≡-×)
  open import Cubical.Data.Fin.Base using (Fin)
  open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.SetTruncation as S
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Morphisms using
    (GroupHom; GroupEquiv; isInKer; isMono; IsGroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using
    (compGroupHom; GroupEquiv→GroupHom; invGroupEquiv; GroupHomDirProd; makeIsGroupHom; isInjective→isMono)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import ThreeByThree using (send; Period)
  open import SplitKernel using (code)
  open import UnstableClient using (quaternionic)
  open import ElevenIntegral using (H; G; Binary; AtTwo; module K)
  open import FiveFibre using (James; Agreement)
  import EighthClassification as Eight
  import EtaFourFibre
  import SevenAlgebra
  import ThirdExponent
  open IsGroupHom

  A = DirProd Eight.Cube Binary
  Y = π'Gr 14 (S₊∙ 7)
  P = DirProd Y G

  size : Iso (fst A) (Fin 128)
  size = compIso (prodIso code binary) (Iso-Fin×Fin-Fin· {8} {16})
    where
    binary : Iso (fst Binary) (Fin 16)
    binary = compIso (prodIso idIso (Iso-Fin×Fin-Fin· {2} {2})) (Iso-Fin×Fin-Fin· {4} {4})

  private
    q : GroupEquiv P H
    q = quaternionic 13
    forget : GroupHom (K.L.group 8) G
    fst forget = fst
    snd forget = makeIsGroupHom λ _ _ → refl

    abstract
      upper : (x : fst Y) → Period 8 Y x
      upper x = multiply Y x 4 2 ∙ cong (pos 4 ℤ[ Y ]·_) (SevenAlgebra.source x)
        ∙ rUnitℤ· Y (pos 4)

      reduce : (x : fst H) → Period 64 H x → Period 8 H x
      reduce x t =
        cong (pos 8 ℤ[ H ]·_) (sym (secEq (fst q) x))
        ∙ send {n = 8} (GroupEquiv→GroupHom q) v
          (≡-× (upper (fst v)) (ThirdExponent.eight 6 (snd v) (cong snd
            (send {n = 64} (GroupEquiv→GroupHom (invGroupEquiv q)) x t))))
        where
        v : fst P
        v = invEq (fst q) x

  module Chart (e : AtTwo) where
    coords : GroupHom A P
    coords = GroupHomDirProd (GroupEquiv→GroupHom Eight.fifteen-seven)
      (compGroupHom (GroupEquiv→GroupHom e) forget)
    i = compGroupHom coords (GroupEquiv→GroupHom q)

    abstract
      exponent : (x : fst A) → Period 8 H (fst i x)
      exponent x = send {n = 8} (GroupEquiv→GroupHom q) (fst coords x)
        (≡-× (upper _) (snd (fst (fst e) (snd x))))

      mono : isMono i
      mono {x} {y} p = ≡-×
        (isoFunInjective (equivToIso (fst Eight.fifteen-seven)) _ _ (cong fst t))
        (isoFunInjective (equivToIso (fst e)) _ _ (kerGroup≡ (K.L.scale 8) (cong snd t)))
        where
        t : fst coords x ≡ fst coords y
        t = isoFunInjective (equivToIso (fst q)) (fst coords x) (fst coords y) p

  module On (h : James) (p : Agreement h) where
    module J = EtaFourFibre.On h p
    private
      project = J.G.fib→A 14

      abstract
        divide : (x : fst H) → isInKer J.include x →
          T.∥ Σ[ v ∈ fst H ] pos 8 ℤ[ H ]· v ≡ x ∥₁
        divide x r = T.rec T.squash₁ (λ { (a , t) →
          T.rec T.squash₁ (λ { (a₁ , t₁) →
            T.rec T.squash₁ (λ { (a₂ , t₂) →
              T.map (λ { (a₃ , t₃) → fst project a₃ ,
                sym (homPresℤ· project a₃ (pos 8))
                ∙ cong (fst project) (multiply J.B a₃ 4 2 ∙ cong (pos 4 ℤ[ J.B ]·_) t₃
                  ∙ multiply J.B a₂ 2 2 ∙ cong (pos 2 ℤ[ J.B ]·_) t₂ ∙ t₁) ∙ t })
                (J.halves a₂) }) (J.halves a₁) }) (J.halves a) })
                (J.G.Ker-A→B⊂Im-fib→A 14 x r)

        reflect : (x : fst H) → Period 8 H x → isInKer J.include x → x ≡ 1π' 15
        reflect x s r = T.rec (S.squash₂ _ _) (λ { (v , t) →
          sym t ∙ reduce v (multiply H v 8 8 ∙ cong (pos 8 ℤ[ H ]·_) t ∙ s) }) (divide x r)

    module With (e : AtTwo) where
      module C = Chart e
      g = compGroupHom C.i J.include
      abstract
        mono : isMono g
        mono = isInjective→isMono g λ x r → C.mono
          (reflect _ (C.exponent x) r ∙ sym (pres1 (snd C.i)))

module Target where
  -- The two-primary subgroup of π₁₆(S⁵) has at most 32 elements:
  -- at most eight stable coordinates and a Klein four-group kernel.
  -- Its nonzero James invariant gives a point outside the E₄ image.
  open import Cubical.Foundations.Prelude
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn using (S₊∙)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'-comm)
  open import Cubical.Algebra.Group.Morphisms using
    (GroupHom; isInIm; isInKer; Ker; IsGroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import StemSeven.TorsionTransfer using (module Torsion)
  open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
  open import StemThree.BoundTransfers using (group-extension; group-equiv-bound; fin-bound)
  open import StemThree.TwoPrimaryReadout using (multiply)
  open import CyclicKernel using (product)
  open import ThreeByThree using (send)
  open import ElevenTwoBound using (module Small)
  open import ElevenStability using (stabilize)
  open import BinaryJamesFour using (E; H; source)
  open import FiveFibre using (James; Agreement)
  import ElevenComplete as C
  import StableParity
  import ElevenFive
  import ElevenLowExponent
  import FourthJamesLive
  open IsGroupHom

  module AtTwo = Torsion source (π'-comm 14 {A = S₊∙ 5}) 8
  B = AtTwo.group

  private
    up : GroupHom B Small.group
    fst up (x , p) = fst stabilize x , send {n = 8} stabilize x p
    snd up = makeIsGroupHom λ x y → kerGroup≡ Small.scale (pres· (snd stabilize) (fst x) (fst y))

    abstract
      stable : Bound 8 (fst Small.group)
      stable = T.rec (isPropBound _ _) (λ d → StableParity.At.B.small d) C.exists

      kernel : Bound 4 (Ker up)
      kernel l f = T.map (λ { (c , controls) → c , λ i j r →
        kerGroup≡ up (kerGroup≡ AtTwo.scale (cong fst (controls i j r))) })
        (group-equiv-bound ElevenFive.kernel (product (fin-bound 2) (fin-bound 2)) l
          (λ i → fst (fst (f i)) , cong fst (snd (f i))))

  abstract
    small : Bound 32 (fst B)
    small = group-extension {m = 8} {n = 4} up (λ l f → stable l (λ i → fst up (f i))) kernel

  module On (h : James) (p : Agreement h) where
    module J = FourthJamesLive.On h p
    abstract
      outside : T.∥ Σ[ x ∈ fst B ] ¬ isInIm E (fst x) ∥₁
      outside = T.map (λ { (x , nz) →
        (pos 63 ℤ[ source ]· x , sym (multiply source x 8 63) ∙ ElevenLowExponent.five x) ,
        λ hit → T.rec Empty.isProp⊥ (λ { (v , t) → nz
          (cong (fst (H h)) (sym t) ∙ J.kills v) }) hit }) J.live

-- The James boundary on π₁₇(S⁹) is injective. Its preceding James
-- invariant on π₁₇(S⁵) is therefore zero, without restricting primes.
-- The mod-two fibre comparison now desuspends every 2-primary class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; compIso)
open import Cubical.Data.Nat using (suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Nat using (ℕ; _^_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using
  (GroupHom; isInIm; isInKer; isInjective; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; compGroupHom; isPropIsInjective)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import ThreeByThree using (send; Period)
open import FiveFibre using (James; Agreement)
open import SevenFibreHopf using (module Adj)
import TwelfthLower
open TwelfthLower.AtFive using (source; E; H; module On)
open import ElevenIntegral using (AtTwo)
open Coordinates using (A; size)
open Target using (B; small)
import BinaryJamesFour as Earlier
import EighthClassification as Eight
import SplitKernel
import FiveJames
import ElevenUnstable
open IsGroupHom

Y = π'Gr 16 (S₊∙ 9)

private
  module Upper = Adj (S₊∙ 8) 15
  module Lower = Adj (S₊∙ 4) 15
  eight : Iso (fst Y) (Fin 8)
  eight = compIso (invIso (equivToIso (fst Eight.seventeen-nine))) SplitKernel.code

module At (h : James) (p : Agreement h) where
  module J = Coordinates.On h p
  module F = J.J.F
  δ = compGroupHom Upper.down (F.B→fib 14)

  private
    module With (e : AtTwo) where
      module L = J.With e
      i = L.C.i
      E₄ = compGroupHom i Earlier.E
      f : GroupHom A B
      fst f x = fst E₄ x , send {n = 8} Earlier.E (fst i x) (L.C.exponent x)
      snd f = makeIsGroupHom λ x y → kerGroup≡ Target.AtTwo.scale (pres· (snd E₄) x y)

      abstract
        cover : (x : fst A) → isInKer f x → isInIm δ (fst L.g x)
        cover x t = T.map (λ { (v , r) → fst Upper.up v ,
          cong (fst (F.B→fib 14)) (Iso.ret (fst Upper.adj) v) ∙ r })
          (J.J.boundary (fst i x) (cong fst t))

        injects : (a : fst B) → ¬ isInIm Earlier.E (fst a) → isInjective δ
        injects a out = Rank.Full.injective f L.g δ size eight small a
          (λ hit → out (T.map (λ { (x , t) → fst i x , cong fst t }) hit)) L.mono cover

  abstract
    injective : isInjective δ
    injective = T.rec2 (isPropIsInjective δ)
      (λ { e (a , out) → With.injects e a out })
      ElevenUnstable.binary (Target.On.outside h p)

    vanishes : (x : fst source) → isInKer (H h) x
    vanishes x = injective _ (cong (fst (F.B→fib 14)) (Iso.ret (fst Upper.adj) _)
      ∙ F.Im-A→B⊂Ker-B→fib 14 _ T.∣ fst Lower.down x , refl ∣₁)

abstract
  primary : (k : ℕ) (x : fst source) → Period (2 ^ k) source x →
    T.∥ Σ[ a ∈ fst (π'Gr 15 (S₊∙ 4)) ] Period (2 ^ suc k) (π'Gr 15 (S₊∙ 4)) a × (fst E a ≡ x) ∥₁
  primary k x t = T.rec T.squash₁ (λ { (h , p) →
    On.primary h p k x t (At.vanishes h p x) }) FiveJames.extension

  desuspend : (k : ℕ) (x : fst source) → Period (2 ^ k) source x → isInIm E x
  desuspend k x t = T.map (λ { (a , z , p) → a , p }) (primary k x t)
