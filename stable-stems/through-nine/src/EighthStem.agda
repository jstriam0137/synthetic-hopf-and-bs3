{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighthStem where

-- The subgroup theorem is subgroup. The homomorphism hom uses the
-- particular bracket ν̄ on the first axis. See cone-criterion below.
module Involutions where
  -- Two commuting involutions give a copy of the Klein four-group
  -- precisely when they are distinct.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
  open import Cubical.Data.Nat.Base using (zero; suc)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Fin.Base using (fzero≠fone)
  import Cubical.Data.Empty as Empty
  open import Cubical.Relation.Nullary using (¬_; isProp¬)
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isMono; isInjective)
  open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; isInjective→isMono; isPropIsMono)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm)

  C₂ = ℤGroup/ 2
  Klein = DirProd C₂ C₂
  e₁ e₂ : fst Klein
  e₁ = (1 , tt) , (0 , tt)
  e₂ = (0 , tt) , (1 , tt)

  module _ (G : Group₀) where
    open GroupStr (snd G)
    private
      module Cyclic (x : fst G) (xx : pos 2 ℤ[ G ]· x ≡ 1g) where
        read : fst C₂ → fst G
        read (zero , _) = 1g
        read (suc _ , _) = x

        send : GroupHom C₂ G
        fst send = read
        snd send = makeIsGroupHom λ
          { (zero , _) b → cong read (GroupStr.·IdL (snd C₂) b) ∙ sym (·IdL (read b))
          ; a (zero , _) → cong read (GroupStr.·IdR (snd C₂) a) ∙ sym (·IdR (read a))
          ; (1 , _) (1 , _) → sym xx ∙ cong (x ·_) (·IdR x)
          ; (suc (suc _) , p) _ → Empty.rec p
          ; _ (suc (suc _) , p) → Empty.rec p }

      interchange : (a b c d : fst G) → c · b ≡ b · c →
        (a · c) · (b · d) ≡ (a · b) · (c · d)
      interchange a b c d p = sym (·Assoc a c (b · d))
        ∙ cong (a ·_) (·Assoc c b d ∙ cong (_· d) p ∙ sym (·Assoc b c d))
        ∙ ·Assoc a b (c · d)

    module Pair (x y : fst G) (nx : ¬ (x ≡ 1g)) (ny : ¬ (y ≡ 1g))
      (xx : pos 2 ℤ[ G ]· x ≡ 1g) (yy : pos 2 ℤ[ G ]· y ≡ 1g)
      (commute : x · y ≡ y · x) where
      private
        module X = Cyclic x xx
        module Y = Cyclic y yy

        swap : (a b : fst C₂) → X.read a · Y.read b ≡ Y.read b · X.read a
        swap (zero , _) b = ·IdL _ ∙ sym (·IdR _)
        swap a (zero , _) = ·IdR _ ∙ sym (·IdL _)
        swap (suc _ , _) (suc _ , _) = commute

      hom : GroupHom Klein G
      fst hom (a , b) = X.read a · Y.read b
      snd hom = makeIsGroupHom λ { (a , b) (c , d) →
        cong₂ _·_ (IsGroupHom.pres· (snd X.send) a c) (IsGroupHom.pres· (snd Y.send) b d)
        ∙ interchange (X.read a) (Y.read b) (X.read c) (Y.read d) (swap c b) }

      first : fst hom e₁ ≡ x
      first = ·IdR x

      second : fst hom e₂ ≡ y
      second = ·IdL y

      private
        kernel : ¬ (x ≡ y) → isInjective hom
        kernel ne ((zero , _) , (zero , _)) p = refl
        kernel ne ((suc _ , _) , (zero , _)) p = Empty.rec (nx (sym first ∙ p))
        kernel ne ((zero , _) , (suc _ , _)) p = Empty.rec (ny (sym second ∙ p))
        kernel ne ((suc _ , _) , (suc _ , _)) p = Empty.rec (ne
          (GroupTheory.·CancelL G x (cong (x ·_) (sym (·IdR x)) ∙ xx ∙ sym p)))

      injective : ¬ (x ≡ y) → isMono hom
      injective ne = isInjective→isMono hom (kernel ne)

      distinct : isMono hom → ¬ (x ≡ y)
      distinct inj e = fzero≠fone {k = 0} (cong snd (inj {e₁} {e₂} (first ∙ e ∙ sym second)))

      criterion : isMono hom ≃ (¬ (x ≡ y))
      criterion = propBiimpl→Equiv {A = isMono hom} {B = ¬ (x ≡ y)}
        (isPropIsMono hom) (isProp¬ _) distinct injective

  commute₈ : (x y : fst (π'Gr 17 (S₊∙ 10))) →
    GroupStr._·_ (snd (π'Gr 17 (S₊∙ 10))) x y ≡ GroupStr._·_ (snd (π'Gr 17 (S₊∙ 10))) y x
  commute₈ = π'-comm 16

-- A marked homomorphism and two equivalent geometric tests for injectivity.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; compEquiv; propBiimpl→Equiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Functions.Embedding using (_↪_; injEmbedding)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms using (isMono; GroupEquiv; GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import Cubical.Algebra.Group.Base using (Group₀)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
open import StableStems.Range using (module Stem)
open import Puppe using (Maps)
open Involutions using (Klein; e₁; e₂; module Pair; commute₈)
open import MarkedProducts public using (ση; ση-nonzero; twice-ση)
open import NuBar public using (ν₁₀; η₁₃; ν₁₄; ν̄; choice-independent; member; computes; unique)
  renaming (nonzero to ν̄-nonzero; twice to twice-ν̄)
import Toda
import ConeEta
import ConeTestEta as Test
import StableProducts
import ConeMarked as M
import ConeClass
import StableStems.ClassicalLow as Low
import EtaSigma
import SphereSections

private
  Y = S₊∙ 10
  G = Stem.G 8 0
  zero = 1π' 18 {A = Y}

-- The two axes are always injective separately. The diagonal is the
-- only possible additional element of the kernel.
module Comparison (x y : fst G) (nx : ¬ (x ≡ zero)) (ny : ¬ (y ≡ zero))
  (xx : pos 2 ℤ[ G ]· x ≡ zero) (yy : pos 2 ℤ[ G ]· y ≡ zero)
  (Null : fst G → Type₀) (prop : (w : fst G) → isProp (Null w))
  (cases : (w : fst G) → Null w → (w ≡ zero) ⊎ (w ≡ y))
  (kill : (w : fst G) → (w ≡ zero) ⊎ (w ≡ y) → Null w) where
  module P = Pair G x y nx ny xx yy (commute₈ x y)
  open P public using (hom; first; second; criterion)

  abstract
    vanishing : Null x ≃ (x ≡ y)
    vanishing = propBiimpl→Equiv (prop x) (ST.squash₂ _ _) from (λ p → kill x (inr p))
      where
      from : Null x → x ≡ y
      from z with cases x z
      ... | inl p = Empty.rec (nx p)
      ... | inr p = p

    separation : isMono hom ≃ (¬ Null x)
    separation = compEquiv criterion (propBiimpl→Equiv (isProp¬ _) (isProp¬ _)
      (λ ne p → ne (fst vanishing p)) (λ nz p → nz (kill x (inr p))))

module Marked = Comparison ν̄ ση ν̄-nonzero ση-nonzero twice-ν̄ twice-ση
  Test.Null (λ _ → ST.squash₂ _ _) Test.null→cases Test.cases→null
open Marked public using (hom; first; second; criterion; vanishing; separation)

-- A null test amounts to extending ν₁₀ over four cells. First extend
-- across η₁₃, then across the coextension of ν₁₄ after the collapse.
-- Only the restriction to the bottom sphere is prescribed.
module Geometry {A : Pointed₀} (a : A →∙ S₊∙ 18)
  (f : S₊∙ 13 →∙ Y) (g : S₊∙ 14 →∙ S₊∙ 13) (h : S₊∙ 17 →∙ S₊∙ 14)
  (x : π' 18 Y) (choices : PT.∥ Toda.Triple.Left f g h ∥₁)
  (value : (p : Toda.Triple.Left f g h) (q : Toda.Triple.Right f g h) →
    x ≡ Toda.Triple.value f g h p q)
  (u : Maps (cofib∙ (fst g)) Y)
  (classifies : (p : Toda.Triple.Left f g h) → ∣ Toda.Triple.extension f g h p ∣₂ ≡ u)
  (unique-extension : (v : Maps (cofib∙ (fst g)) Y) →
    ST.map (_∘∙ PointedArrow.quotient g) v ≡ ∣ f ∣₂ → v ≡ u) where
  module T = Toda.Triple f g h
  module C = PointedArrow g

  Null = ST.map (_∘∙ a) x ≡ ∣ const∙ A Y ∣₂

  module At (q : T.Right) where
    attach = T.coextension q ∘∙ a
    module D = PointedArrow attach
    X = D.Cofiber
    bottom = D.quotient ∘∙ C.quotient
    Extends = PT.∥ Σ[ v ∈ (X →∙ Y) ] ∣ v ∘∙ bottom ∣₂ ≡ ∣ f ∣₂ ∥₁

    private
      abstract
        formula : (p : T.Left) → ST.map (_∘∙ a) x ≡ ∣ T.extension p ∘∙ attach ∣₂
        formula p = cong (ST.map (_∘∙ a)) (value p q)
          ∙ cong ∣_∣₂ (∘∙-assoc (T.extension p) (T.coextension q) a)

        extend : Null → Extends
        extend z = PT.rec PT.squash₁ (λ p → PT.map (build p)
          (Iso.fun ST.PathIdTrunc₀Iso (sym (formula p) ∙ z))) choices
          where
          build : (p : T.Left) (b : T.extension p ∘∙ attach ≡ const∙ _ _) →
            Σ[ v ∈ (X →∙ Y) ] ∣ v ∘∙ bottom ∣₂ ≡ ∣ f ∣₂
          build p b = v , cong ∣_∣₂ (sym (∘∙-assoc v D.quotient C.quotient)
            ∙ cong (_∘∙ C.quotient) (D.specified-extension-codomain (T.extension p) b)
            ∙ C.specified-extension-codomain f p)
            where
            v : X →∙ Y
            v = D.specified-extension (T.extension p) b

        restrict : Extends → Null
        restrict e = PT.rec2 (ST.squash₂ _ _)
          (λ p → λ { (v , t) → formula p ∙ cong (ST.map (_∘∙ attach))
            (classifies p ∙ sym (unique-extension ∣ v ∘∙ D.quotient ∣₂
              (cong ∣_∣₂ (∘∙-assoc v D.quotient C.quotient) ∙ t)))
            ∙ cong ∣_∣₂ (∘∙-assoc v D.quotient attach
              ∙ cong (v ∘∙_) D.quotient-null
              ∙ constantPointed≡ (v ∘∙ const∙ _ _) (funExt λ _ → snd v)) }) choices e

    extension-test : Null ≃ Extends
    extension-test = propBiimpl→Equiv (ST.squash₂ _ _) PT.squash₁ extend restrict

module Cells = Geometry Test.collapse ν₁₀ η₁₃ ν₁₄ ν̄
  (PT.map fst NuBar.B.choices) computes ConeEta.TodaCone.extension
  ConeEta.TodaCone.classifies ConeEta.TodaCone.unique

-- The second coset exists independently of the identification of ν̄.
-- The target class is canonical and its preimage is merely inhabited.
module Cone = ConeClass.Marked (Test.Covariant.On.mono M.η₁₀)

module LowerBound {B : Pointed₀} (i : GroupHom G (π'Gr 17 B))
  (z : π' 18 B) (nz : ¬ (z ≡ 1π' 18))
  (preimage : PT.∥ Σ[ t ∈ fst G ] fst i t ≡ z ∥₁)
  (x : fst G) (nx : ¬ (x ≡ zero)) (xx : pos 2 ℤ[ G ]· x ≡ zero)
  (killed : fst i x ≡ 1π' 18)
  (order : (t : fst G) → fst i t ≡ z → pos 2 ℤ[ G ]· t ≡ zero) where

  -- A choice of preimage specifies the second axis. The first is fixed.
  MarkedSubgroup = Σ[ f ∈ GroupHom Klein G ] isMono f ×
    ((fst f e₁ ≡ x) × (fst i (fst f e₂) ≡ z))

  private
    module Choose (t : fst G) (p : fst i t ≡ z) where
      nt : ¬ (t ≡ zero)
      nt a = nz (sym p ∙ cong (fst i) a ∙ IsGroupHom.pres1 (snd i))

      ne : ¬ (x ≡ t)
      ne a = nz (sym p ∙ cong (fst i) (sym a) ∙ killed)

      module P = Pair G x t nx nt xx (order t p) (commute₈ x t)
      subgroup : MarkedSubgroup
      subgroup = P.hom , P.injective ne , P.first , cong (fst i) P.second ∙ p

  -- Transport the two marked axes along any of the stable charts.
  module At {H : Group₀} (e : GroupEquiv G H) where
    Subgroup = Σ[ f ∈ GroupHom Klein H ] isMono f × (fst f e₁ ≡ fst (fst e) x)
    send : MarkedSubgroup → Subgroup
    send (f , inj , mark , _) = g , injects , cong (fst (fst e)) mark
      where
      g = compGroupHom f (GroupEquiv→GroupHom e)
      injects : isMono g
      injects {a} {b} p = inj {a} {b} (sym (retEq (fst e) (fst f a))
        ∙ cong (invEq (fst e)) p ∙ retEq (fst e) (fst f b))

  abstract
    twice-target : pos 2 ℤ[ π'Gr 17 B ]· z ≡ 1π' 18
    twice-target = PT.rec (ST.squash₂ _ _) (λ { (t , p) →
      cong (pos 2 ℤ[ π'Gr 17 B ]·_) (sym p) ∙ sym (homPresℤ· i t (pos 2))
      ∙ cong (fst i) (order t p) ∙ IsGroupHom.pres1 (snd i) }) preimage

    outside : PT.∥ Σ[ t ∈ fst G ] (¬ (t ≡ zero)) × (¬ (t ≡ x)) ∥₁
    outside = PT.map (λ { (t , p) → t ,
      (λ a → nz (sym p ∙ cong (fst i) a ∙ IsGroupHom.pres1 (snd i))) ,
      (λ a → nz (sym p ∙ cong (fst i) a ∙ killed)) }) preimage

    subgroup : PT.∥ MarkedSubgroup ∥₁
    subgroup = PT.map (λ { (t , p) → Choose.subgroup t p }) preimage

    four : PT.∥ fst Klein ↪ fst G ∥₁
    four = PT.map (λ { (f , inj , _) → fst f , injEmbedding ST.squash₂ inj }) subgroup

    spheres : (k : ℕ) → PT.∥ At.Subgroup (Stem.stabilize 8 k) ∥₁
    spheres k = PT.map (At.send (Stem.stabilize 8 k)) subgroup

    spectrum : (k : ℕ) → PT.∥ At.Subgroup (SphereSections.from-base 8 k) ∥₁
    spectrum k = PT.map (At.send (SphereSections.from-base 8 k)) subgroup

    separates : (t : fst G) → ¬ (fst i t ≡ 1π' 18) → ¬ (t ≡ x)
    separates t nonzero p = nonzero (cong (fst i) p ∙ killed)

private
  abstract
    twice-η : pos 2 ℤ[ Stem.G 1 7 ]· ∣ M.η₁₀ ∣₂ ≡ 1π' 11
    twice-η = cong (pos 2 ℤ[ Stem.G 1 7 ]·_) (sym (Low.first-at-one 7))
      ∙ sym (homPresℤ· (GroupEquiv→GroupHom (Low.first 7)) (1 , tt) (pos 2))
      ∙ IsGroupHom.pres1 (snd (Low.first 7))

module Bound = LowerBound {B = M.Cη₁₀} (π'∘∙Hom 17 (PointedArrow.quotient M.η₁₀))
  Cone.double Cone.double-nonzero (Test.Covariant.On.image M.η₁₀ Cone.double Cone.kernel)
  ση ση-nonzero twice-ση EtaSigma.killed (ConeClass.Order.On.twice M.η₁₀ twice-η Cone.V M.ν₁₅)
open Bound public using (MarkedSubgroup; subgroup; four; outside; spheres; spectrum)

-- Nonvanishing of i₊(ν̄) suffices for injectivity. The comparison with
-- the double can also be read from Epsilon.detect and NineProducts.epsilon.
i₊ : GroupHom G (π'Gr 17 M.Cη₁₀)
i₊ = π'∘∙Hom 17 (PointedArrow.quotient M.η₁₀)

abstract
  four-Vν : pos 4 ℤ[ π'Gr 17 M.Cη₁₀ ]· Cone.Vν ≡ 1π' 18
  four-Vν = multiply (π'Gr 17 M.Cη₁₀) Cone.Vν 2 2 ∙ Bound.twice-target

  sufficient : ¬ (fst i₊ ν̄ ≡ 1π' 18) → isMono hom
  sufficient nz = Marked.P.injective (Bound.separates ν̄ nz)

-- Both cone tests have the same kernel. For the covariant one we
-- use excision together with ησ = ση and the chart on π₁₈(S¹¹).
module Kernel {B : Pointed₀} (i : GroupHom G (π'Gr 17 B))
  (z : fst G) (two : pos 2 ℤ[ G ]· z ≡ zero)
  (kill : fst i z ≡ 1π' 18)
  (η : GroupHom (Stem.G 7 2) G)
  (chart : GroupEquiv (ℤGroup/ 240) (Stem.G 7 2))
  (σ : fst (Stem.G 7 2)) (at-one : fst (fst chart) (1 , tt) ≡ σ)
  (mark : fst η σ ≡ z)
  (exact : (t : fst G) → fst i t ≡ 1π' 18 →
    PT.∥ Σ[ v ∈ fst (Stem.G 7 2) ] fst η v ≡ t ∥₁)
  (Null : fst G → Type₀) (prop : (w : fst G) → isProp (Null w))
  (cases : (w : fst G) → Null w → (w ≡ zero) ⊎ (w ≡ z))
  (killed : (w : fst G) → (w ≡ zero) ⊎ (w ≡ z) → Null w) where
  private
    module A = Test.Parity chart η z (cong (fst η) at-one ∙ mark) two

  abstract
    same-kernel : (t : fst G) → (fst i t ≡ 1π' 18) ≃ Null t
    same-kernel t = propBiimpl→Equiv (ST.squash₂ _ _) (prop t) forward back
      where
      forward : fst i t ≡ 1π' 18 → Null t
      forward p = PT.rec (prop t) (λ { (v , e) →
        subst Null e (killed (fst η v) (A.cases v)) }) (exact t p)
      back : Null t → fst i t ≡ 1π' 18
      back p with cases t p
      ... | inl a = cong (fst i) a ∙ IsGroupHom.pres1 (snd i)
      ... | inr a = cong (fst i) a ∙ kill

    criterion-at : (t : fst G) → (¬ Null t) ≃ (¬ (fst i t ≡ 1π' 18))
    criterion-at t = propBiimpl→Equiv (isProp¬ _) (isProp¬ _)
      (λ a b → a (fst (same-kernel t) b))
      (λ a b → a (invEq (same-kernel t) b))

module K = Kernel {B = M.Cη₁₀} i₊ ση twice-ση EtaSigma.killed (π'∘∙Hom 17 M.η₁₀)
  (seventh-stem 2) ∣ EtaSigma.σ₁₁ ∣₂ (seventh-stem-at-one 2) EtaSigma.commute
  (Test.Covariant.On.bottom-image M.η₁₀)
  Test.Null (λ _ → ST.squash₂ _ _) Test.null→cases Test.cases→null
open K public using (same-kernel)

cone-criterion : isMono hom ≃ (¬ (fst i₊ ν̄ ≡ 1π' 18))
cone-criterion = compEquiv separation (K.criterion-at ν̄)
