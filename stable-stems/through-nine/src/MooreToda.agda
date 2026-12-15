{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreToda where

module Projection where
  -- The two possible top classes of a map S²⁰ → M(ℤ/2,12).
  -- The nonzero option is the literal suspension of the right-hand
  -- entry of ⟨η,2,8σ₂⟩, using the specified seventh-stem generator.

  open import Cubical.Foundations.Prelude
  open import SuspensionComposition using (module StableDegree)
  open import Cubical.Foundations.Pointed
  open import Cubical.Data.Nat using (_·_)
  open import Cubical.Data.Nat.Mod using (_mod_)
  open import Cubical.Data.Fin.Base using (Fin; toℕ-injective)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
  open import Cubical.Data.Unit using (tt)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.Susp.Base using (suspFun∙)
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as PT
  open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom; compGroupEquiv)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
  open import StemSeven.Residues using (reduce)
  import StemSeven.EtaPre as Pre
  open import MarkedSeventh using (seventh-stem; seventh-stem-at-one)
  open import HigherStems.HopfPrimary using (module Seven; σ₂; σ₂-class)
  open import HigherStems.ScalarComposition using (degree; pinchMultiple-class)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
  import LowMoore
  import NinthStemCandidate as N
  import SevenSplit

  -- The marked 2-primary representative is 225σ. Eight multiples
  -- give residue 120 mod 240, the only nonzero class killed by two.
  private
    C = ℤGroup/ 240
    half : Fin 240
    half = 120 , tt

    abstract
      residue : pos 8 ℤ[ C ]· (pos 225 ℤ[ C ]· (1 , tt)) ≡ half
      residue = toℕ-injective {k = 240} (reduce 239 (pos 225 ℤ[ C ]· (1 , tt)) 8
        ∙ cong (λ n → (8 · n) mod 240) (reduce 239 (1 , tt) 225))

    G = Seven.G 4
    chart : GroupEquiv C G
    chart = compGroupEquiv (seventh-stem 2) (compGroupEquiv (Seven.step 2) (Seven.step 3))

    module Half = SevenSplit.Half 239 120 refl G chart

    abstract
      marked : fst (fst (seventh-stem 2)) half ≡ ∣ N.right-base ∣₂
      marked = cong (fst f) (sym residue)
        ∙ homPresℤ· f (pos 225 ℤ[ C ]· (1 , tt)) (pos 8)
        ∙ cong (pos 8 ℤ[ Seven.G 2 ]·_) (homPresℤ· f (1 , tt) (pos 225)
          ∙ cong (pos 225 ℤ[ Seven.G 2 ]·_) (seventh-stem-at-one 2) ∙ sym (σ₂-class 2))
        ∙ pinchMultiple-class 17 8 (σ₂ 2)
        where
        f : GroupHom C (Seven.G 2)
        f = GroupEquiv→GroupHom (seventh-stem 2)

  abstract
    at-half : fst (fst chart) half ≡ ∣ suspFun∙ (fst N.right) ∣₂
    at-half = cong (fst (fst (Seven.step 3))) (cong (fst (fst (Seven.step 2))) marked)
      ∙ cong ∣_∣₂ (sym (Pre.With.to-normal N.right))

    midpoint : pos 120 ℤ[ G ]· fst (fst chart) (1 , tt) ≡ ∣ suspFun∙ (fst N.right) ∣₂
    midpoint = sym (homPresℤ· (GroupEquiv→GroupHom chart) (1 , tt) (pos 120))
      ∙ cong (fst (fst chart)) (toℕ-injective {k = 240} (reduce 239 (1 , tt) 120)) ∙ at-half

    either : (x : π' 20 (S₊∙ 13)) → pos 2 ℤ[ G ]· x ≡ 1π' 20 →
      (x ≡ 1π' 20) ⊎ (x ≡ ∣ suspFun∙ (fst N.right) ∣₂)
    either x p = Sum.rec inl (λ h → inr (h ∙ midpoint)) (Half.values x p)

  -- The quotient map to the top sphere is killed by postcomposition
  -- with degree two. Freudenthal identifies that action with doubling.
  private
    module M = LowMoore.Space 11 2
    module L = M.Into (S₊∙ 13)
    q = connecting∙ (fst N.middle)
    d = degree 12 2

    abstract
      null : ∣ d ∘∙ q ∣₂ ≡ ∣ const∙ M.M (S₊∙ 13) ∣₂
      null = L.killed ∣ d ∣₂ PT.∣ ∣ idfun∙ (S₊∙ 13) ∣₂ ,
        pinchMultiple-class 12 2 (idfun∙ (S₊∙ 13)) ∣₁


  abstract
    killed : (x : π' 20 (PointedArrow.Cofiber N.middle)) →
      pos 2 ℤ[ G ]· fst (π'∘∙Hom 19 q) x ≡ 1π' 20
    killed = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      sym (StableDegree.scale 7 4 2 (q ∘∙ f)) ∙ cong ∣_∣₂ (sym (∘∙-assoc d q f))
      ∙ cong (ST.map (_∘∙ f)) null
      ∙ cong ∣_∣₂ (constantPointed≡ (const∙ _ _ ∘∙ f) refl)

module Readout where
  -- The cone test of an extension depends only on the top-cell projection.
  -- If this projection is Σ(8σ₂), the extension reads the actual Toda coset.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.Isomorphism using (Iso)
  import Cubical.Data.Sum as Sum
  import Cubical.Data.Empty as Empty
  open import Cubical.Data.Unit using (tt)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.Relation.Nullary using (¬_)
  open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
  open import Cubical.HITs.Susp using (suspFun∙)
  import Cubical.HITs.Pushout.Base as P
  open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Connected using (isConnectedSubtr)
  open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupEquiv→GroupHom)
  open import Cubical.Algebra.Group.Properties using (module GroupTheory)
  open import SpectrumCharts using (from-base)
  open import NineSpectrumCone using (test)
  open import MuReadout using (W; μ-bar; computes; independent)
  open import NinthStemCandidate using (left; middle; right; module Bracket; right-zero)
  import HigherStems.TodaCofiber as Toda
  import MuVariation
  open import StemSeven.JamesCyclicImage using (module Argument)
  import JamesExact
  module D = Projection

  private
    open IsGroupHom
    module C = Toda.For left middle right
    module J = JamesExact.Cell 10 (sphereConnected 12) 10 middle
    module V = MuVariation.Right {n = 18} {C = S₊∙ 12} (fst left) middle right
      (isConnectedSubtr 3 9 (sphereConnected 11))
    module B = GroupStr (snd W)
    M = C.Middle.Cofiber
    top = π'∘∙Hom 19 C.collapse
    mark = ∣ suspFun∙ (fst right) ∣₂
    detect = compGroupHom (GroupEquiv→GroupHom (from-base 9 0)) test

    abstract
      agrees : C.collapse ≡ J.project
      agrees = ΣPathP (funExt (λ { (P.inl tt) → refl ; (P.inr x) → refl ; (P.push y i) → refl }) , refl)

  module _ (p : Bracket.LeftNull) where
    evaluate : GroupHom (π'Gr 19 M) W
    evaluate = compGroupHom (π'∘∙Hom 19 (C.extension p)) detect

    private
      abstract
        -- A right-null variation adds any composite through η. Independence
        -- on the cone thus forces the test to kill every such composite.
        bottom : (v : π' 20 (S₊∙ 12)) →
          isInKer evaluate (fst (π'∘∙Hom 19 C.Middle.quotient) v)
        bottom = ST.elim (λ _ → isProp→isSet (B.is-set _ _)) λ w →
          let u = ∣ left ∘∙ w ∣₂ in
          cong (fst detect) (cong ∣_∣₂ (sym (∘∙-assoc (C.extension p) C.Middle.quotient w)
            ∙ cong (_∘∙ w) (C.extension-restrict p)))
          ∙ T.rec (B.is-set (fst detect u) B.1g) (λ q →
            let a = Bracket.value (p , q) in
            GroupTheory.1gUniqueR W (fst detect a)
              (sym (pres· (snd detect) a u)
                ∙ independent (_ , V.realize p q w) (Bracket.from-choices (p , q))))
            (Iso.fun ST.PathIdTrunc₀Iso right-zero)

        zero : (x : π' 20 M) → isInKer top x → isInKer evaluate x
        zero x h = T.rec (B.is-set _ _) (λ { (v , e) → cong (fst evaluate) (sym e) ∙ bottom v })
          (J.At.exact 19 (3 , refl) x (cong (λ f → fst (π'∘∙Hom 19 f) x) (sym agrees) ∙ h))

    abstract
      -- Compare with the canonical coextension over each chosen right nullhomotopy.
      on-mark : (x : π' 20 M) → fst top x ≡ mark → fst evaluate x ≡ μ-bar
      on-mark x h = T.rec (B.is-set _ _) (λ q →
        Argument.transfer top evaluate zero x ∣ C.coextension q ∣₂
          (h ∙ sym (cong ∣_∣₂ (C.coextension-collapse q)))
        ∙ cong (fst detect) (cong ∣_∣₂ (C.factorization p q))
        ∙ sym (computes (Bracket.from-choices (p , q)))) (Iso.fun ST.PathIdTrunc₀Iso right-zero)

      -- Exactness excludes the zero projection whenever the test detects a class.
      forced-top : (x : π' 20 M) → ¬ isInKer evaluate x → fst top x ≡ mark
      forced-top x nz = Sum.rec (λ z → Empty.rec (nz (zero x z))) (λ h → h)
        (D.either (fst top x) (D.killed x))

      read : (x : π' 20 M) → ¬ isInKer evaluate x → fst evaluate x ≡ μ-bar
      read x nz = on-mark x (forced-top x nz)

-- The stable Toda bracket ⟨η, 2, 8σ₂⟩ is exactly the nonzero coset
-- modulo products. Its members have third coordinate one in every
-- chart arising from the low Moore construction.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Univalence using (hPropExt)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Exact using (im∈ker; ker∈im)
open import Cubical.Foundations.HLevels using (isPropΠ)
import Cubical.Data.Empty as Empty
import Cubical.Data.Sum as Sum
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StableStems.Range using (module Stem)
open import SpectrumCharts using (G; from-base; module Products)
open Products using (image)
open import MuClassification using (C₂; Candidate; exists)
open import SixClassification using (P)
open import NinthStemCandidate using (module Bracket; left-zero)
open import MuReadout using (W; μ-bar; forward; backward; Represents)
open import NineClassification using (μ; stable; spectrum; moore; module Coordinates)
open import HopfCoordinates using (V) renaming (at-nine to sphere-nine)
open import Cubical.Data.Int.Base using (ℤ)
import NineKernel as E
open import NineSpectrumCone using (test; bottom; at-nine; at-cone; vanishes; Factors)
import NineDecomposables as D
import MooreDescent

private
  module L = GroupStr (snd W)
  module F = GroupStr (snd C₂)
  e = fst (from-base 9 0)

  abstract
    identify : (c : Candidate) (p : Bracket.LeftNull) →
      fst test (D.stabilized c) ≡ μ-bar
    identify c p = T.rec (L.is-set _ _) (λ { (x , q) →
      sym q ∙ Readout.read p x (λ h → D.detected c (sym q ∙ h)) })
      (MooreDescent.On.descends c p)

    recover : (x : fst (Stem.G 9 0)) → fst test (image 9 0 x) ≡ μ-bar → Bracket.Member x
    recover x p = T.rec T.squash₁ (λ { ((y , m) , q) →
      subst Bracket.Member (sym (retEq e y) ∙ cong (invEq e) q ∙ retEq e x) m })
      (backward (image 9 0 x) p)

abstract
  comparison : (c : Candidate) → fst test (D.stabilized c) ≡ μ-bar
  comparison c = T.rec (L.is-set _ _) (identify c) (Iso.fun ST.PathIdTrunc₀Iso left-zero)

  canonical : μ-bar ≡ D.generator
  canonical = T.rec (L.is-set _ _) (λ c → sym (D.computes c ∙ comparison c)) exists

  nonzero : ¬ (μ-bar ≡ L.1g)
  nonzero p = D.nonzero (sym canonical ∙ p)

  contains : (c : Candidate) → Bracket.Member (μ c)
  contains c = recover (μ c) (comparison c)

  in-spectrum : (c : Candidate) → Represents (D.stabilized c)
  in-spectrum c = backward _ (comparison c)

  membership : (x : fst (Stem.G 9 0)) → Bracket.Member x ≡ Represents (image 9 0 x)
  membership x = hPropExt T.squash₁ T.squash₁ (λ m → T.∣ (x , m) , refl ∣₁)
    (λ r → recover x (forward _ r))

  -- This description makes no choice of Moore representative or basis.
  indecomposables : (x : fst (G 9 0)) → Represents x ≡ (¬ Factors x)
  indecomposables x = hPropExt T.squash₁ (isPropΠ λ _ → Empty.isProp⊥)
    (λ m f → nonzero (sym (forward x m) ∙ vanishes x f))
    (λ n → backward x (Sum.rec
      (λ z → Empty.rec (T.rec Empty.isProp⊥ n (ker∈im (at-nine x) z)))
      (λ h → h ∙ sym canonical)
      (D.alternatives (fst test x) (im∈ker (at-cone _) T.∣ x , refl ∣₁))))

  sphere-criterion : (x : fst (Stem.G 9 0)) → Bracket.Member x ≡ (¬ Factors (image 9 0 x))
  sphere-criterion x = membership x ∙ indecomposables (image 9 0 x)

module Chart (c : Candidate) where
  private
    module A = D.On c
    h = fst A.chart
    s = fst (spectrum c 0)

    abstract
      value : (v : fst P) → fst test (fst s v) ≡ fst (fst h (snd (snd v)))
      value v = A.reads (fst s v) ∙ cong (λ z → fst (fst h (snd (snd z)))) (retEq s v)

      one : fst (fst h (1 , tt)) ≡ μ-bar
      one = A.generator ∙ cong (fst test) (moore c) ∙ comparison c

      extract : (v : fst P) → fst test (fst s v) ≡ μ-bar → snd (snd v) ≡ (1 , tt)
      extract v p = sym (retEq h _) ∙ cong (invEq h)
        (kerGroup≡ bottom (sym (value v) ∙ p ∙ sym one)) ∙ retEq h (1 , tt)

      realize : (v : fst P) → snd (snd v) ≡ (1 , tt) → fst test (fst s v) ≡ μ-bar
      realize v p = value v ∙ cong (λ b → fst (fst h b)) p ∙ one

  abstract
    spectrum-coordinates : (v : fst P) → Represents (fst s v) ≡ (snd (snd v) ≡ (1 , tt))
    spectrum-coordinates v = hPropExt T.squash₁ (F.is-set _ _)
      (λ m → extract v (forward (fst s v) m))
      (λ p → backward _ (realize v p))

    coordinates : (v : fst P) →
      Bracket.Member (fst (fst (stable c)) v) ≡ (snd (snd v) ≡ (1 , tt))
    coordinates v = membership (fst (fst (stable c)) v) ∙ spectrum-coordinates v

    -- The bit recording membership survives both critical suspensions.
    on-nine : (v : fst V) →
      Bracket.Member (fst E.stable (fst (fst (sphere-nine c)) v)) ≡ (snd (snd (snd v)) ≡ (1 , tt))
    on-nine (t , x , y , z) = cong Bracket.Member (Coordinates.double c (t , x , y , z))
      ∙ coordinates (Coordinates.reduce (t , x , y , z))

    on-ten : (k : ℤ) (v : fst P) →
      Bracket.Member (fst E.E₁₀ (fst (fst (Coordinates.at-ten c)) (k , v))) ≡ (snd (snd v) ≡ (1 , tt))
    on-ten k v = cong Bracket.Member (Coordinates.suspend-ten c k v) ∙ coordinates v
