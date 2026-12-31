{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module FiveConeClearance where

-- A first cyclic group of order five, followed by two or three gaps.
-- Its Moore generator kills the corresponding range in the
-- comparison cone. The resulting vanishing holds for maps to
-- a 23-type or a 24-type, respectively.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; isInjective; isSurjective; GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StableStems.ClassicalLow using (first)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Foundations.Equiv using (isEquiv; _≃_)
open import StableSecond using (second-stem)
open import HigherStems.ScalarComposition using (degree; source-degree)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.CyclicPower using (module Generated)
open import CellObstruction using (pointed)
open import HopfKernel.AttachmentKernel using (post-surjective)
open import TripleCriterion using (higher)
import SuspendedClasses
import ConeEdge
open IsGroupHom
open ST using (∣_∣₂)

open import Cubical.Foundations.HLevels using (isOfHLevel)
open import Cubical.Data.Int using (·Comm; ·suc→0)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.ZAction using (ℤ·≡·)
open import StableStems.ClassicalLow using () renaming (degree to integral)
open import StableStems.Range using (module Stem)
open import HigherStems.ScalarComposition using (target-degree)
import SyntheticGeometry.Cellular.HomotopyDimension as Dim
import Cubical.HITs.Truncation as Tr

k = 4
d = degree 20 (suc k)
private
  c : isConnectedFun 21 (fst d)
  c = isConnectedFunCancel' (fst d) (λ _ → tt) 21
    (isConnected→isConnectedFun _ (sphereConnected 21))
    (isConnected→isConnectedFun _ (isConnectedSubtr 21 1 (sphereConnected 21)))
  module M = ConeEdge.At 21 20 d (sphereConnected 21) c using (module In; module L; Y; j)
X = M.Y
low = π'Gr 20 X
x = ∣ M.j ∣₂
module L = GroupStr (snd low)
abstract
  connected : isConnected 22 (typ X)
  connected = isConnectedCofib 20 {f = fst d} c

  killed : pos (suc k) ℤ[ low ]· x ≡ 1π' 21
  killed = sym (source-degree 20 (suc k) M.j) ∙ pointed (M.j ∘∙ d)
    T.∣ P.inl tt , funExt (λ z → sym (P.push z)) ∣₁

module Span = Generated low x k killed using (hom; map)

abstract
  covers : isSurjective Span.hom
  covers v = T.map (λ { (w , t) →
    let (z , p) = πₙ'Sⁿ-gen-by-idfun 20 w
        i = (1 , tt)
    in z ℤ[ ℤGroup/ suc k ]· i , homPresℤ· Span.hom i z
      ∙ cong (z ℤ[ low ]·_) (L.·IdR _ ∙ cong ∣_∣₂ (sym (∘∙-idˡ M.j)))
      ∙ sym (homPresℤ· (M.L.A→B 20) ∣ idfun∙ (S₊∙ 21) ∣₂ z)
      ∙ cong (fst (M.L.A→B 20)) (sym p) ∙ t })
    (post-surjective 20 M.j (inrConnected 22 (λ _ → tt) (fst d)
      (isConnected→isConnectedFun 22 (sphereConnected 21))) v)

private
  module Edge = M.In 20 (19 , refl) using (lifts; u)
  Integers = Stem.G 0 19
  s = fst (Stem.step 0 18)
  module Edge₁ = M.In 21 (18 , refl) using (lifts)
  abstract
    base : (z : fst (Stem.G 0 18)) → fst Edge.u (fst s z) ≡ pos 5 ℤ[ Integers ]· fst s z
    base = ST.elim (λ _ → ST.isSetPathImplicit) λ g → target-degree g 5

    cancel : {V : Group₀} (e : GroupEquiv V ℤGroup) (z : fst V) →
      pos 5 ℤ[ V ]· z ≡ GroupStr.1g (snd V) → z ≡ GroupStr.1g (snd V)
    cancel {V} e z p = sym (retEq (fst e) z) ∙ cong (invEq (fst e)) (value ∙ sym (pres1 (snd f)))
      ∙ retEq (fst e) (GroupStr.1g (snd V))
      where
      f : GroupHom V ℤGroup
      f = GroupEquiv→GroupHom e
      value : fst f z ≡ pos 0
      value = ·suc→0 (fst f z) 4 (·Comm (fst f z) (pos 5) ∙ ℤ·≡· (pos 5) (fst f z)
        ∙ sym (homPresℤ· f z (pos 5)) ∙ cong (fst f) p ∙ pres1 (snd f))

    mono : isInjective Edge.u
    mono z p = cancel (integral 19) z (cong (pos 5 ℤ[ Integers ]·_) (sym (secEq s z)) ∙ sym (base (invEq s z))
        ∙ cong (fst Edge.u) (secEq s z) ∙ p)

  module Binary (n : ℕ) (h : GroupEquiv (ℤGroup/ 2) (π'Gr (suc n) (S₊∙ 21)))
      (suspends : isEquiv (fst (suspMapπ'Hom {A = S₊∙ 20} n))) where
    H = π'Gr (suc n) (S₊∙ 21)
    i = π'∘∙Hom (suc n) d
    t : π' (suc n) (S₊∙ 20) ≃ fst H
    t = fst (suspMapπ'Hom {A = S₊∙ 20} n) , suspends
    abstract
      acts : (z : π' (suc n) (S₊∙ 20)) → fst i (fst t z) ≡ fst t z
      acts = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        let v = fst t ST.∣ g ∣₂
            op = GroupStr._·_ (snd H) v
            two = Chart.period 1 H h v
        in target-degree g 5 ∙ cong op (cong op (cong op two) ∙ two) ∙ GroupStr.·IdR (snd H) v

      fixed : (v : fst H) → fst i v ≡ v
      fixed v = cong (fst i) (sym (secEq t v)) ∙ acts (invEq t v) ∙ secEq t v

      complex : (v : fst H) → fst (M.L.A→B (suc n)) (fst i v) ≡ 1π' (suc (suc n))
      complex = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        pointed (M.j ∘∙ (d ∘∙ g)) T.∣ P.inl tt , funExt (λ z → sym (P.push (fst g z))) ∣₁

      dies : (v : fst H) → fst (M.L.A→B (suc n)) v ≡ 1π' (suc (suc n))
      dies v = cong (fst (M.L.A→B (suc n))) (sym (fixed v)) ∙ complex v

  module E₁ = Binary 20 (first 18) (snd (fst (Stem.step 1 17))) using (dies; fixed)
  module E₂ = Binary 21 (second-stem 17) (snd (fst (Stem.step 2 16))) using (dies)
  abstract
    gap-M : isContr (π' 22 X)
    gap-M = 1π' 22 , λ y → T.rec (ST.squash₂ _ _) (λ { (v , t) → sym (E₁.dies v) ∙ t })
      (Edge.lifts mono y)

    gap₂ : isContr (π' 23 X)
    gap₂ = 1π' 23 , λ y → T.rec (ST.squash₂ _ _) (λ { (v , t) → sym (E₂.dies v) ∙ t })
      (Edge₁.lifts (λ v p → sym (E₁.fixed v) ∙ p) y)

    dimension : Dim.Dimension ℓ-zero 22 (typ X)
    dimension = Dim.pushout 21 (λ _ → tt) (fst d) (Dim.sphere 21)
      (λ P c → T.map (λ p _ → p) (Dim.inhabited (isConnectedSubtr 1 22 (c tt))))
      (Dim.weaken (Dim.sphere 21))

module Over (G : Pointed₀) (cg : isConnected 22 (typ G))
  (e : GroupEquiv (ℤGroup/ suc k) (π'Gr 20 G)) (gap : isContr (π' 22 G))
  (w : S₊∙ 21 →∙ G) (mark : ∣ w ∣₂ ≡ fst (fst e) (1 , tt))
  (late : isContr (π' 23 G)) (q : w ∘∙ d ≡ const∙ _ G) where

  include : X →∙ G
  fst include (P.inl _) = pt G
  fst include (P.inr z) = fst w z
  fst include (P.push z i) = fst (q (~ i)) z
  snd include = refl
  b = π'∘∙Hom 20 include

  private
    c₁ : isConnectedFun 21 (fst include)
    c₁ = isConnectedFunCancel' (fst include) (λ _ → tt) 21
      (isConnected→isConnectedFun _ cg)
      (isConnected→isConnectedFun _ (isConnectedSubtr 21 1 connected))
  module C = ConeEdge.At 21 20 include connected c₁
  module A = C.In 20 (19 , refl)
  module B = C.In 21 (18 , refl)

  private
    E = GroupEquiv→GroupHom e
    module L₀ = Chart k (π'Gr 20 G) e
    module N = GroupStr (snd (π'Gr 20 G))
    module K = GroupStr (snd (π'Gr 20 C.Y))

    abstract
      reads : fst b x ≡ fst E (1 , tt)
      reads = SuspendedClasses.pointed (isConnectedSubtr 3 19 cg)
        (include ∘∙ M.j) w refl ∙ mark

      all : (i : fst (ℤGroup/ suc k)) → fst b (Span.map i) ≡ fst E i
      all i = homPresℤ· b x (pos (fst i)) ∙ cong (pos (fst i) ℤ[ π'Gr 20 G ]·_) reads
        ∙ sym (homPresℤ· E (1 , tt) (pos (fst i)))
        ∙ cong (fst E) (Chart.generates k _ Cubical.Algebra.Group.MorphismProperties.idGroupEquiv i)

      inj : isInjective b
      inj v p = T.rec (ST.squash₂ _ _) (λ { (i , t) → sym t
        ∙ cong Span.map (sym (retEq (fst e) i) ∙ cong (invEq (fst e))
          (sym (all i) ∙ cong (fst b) t ∙ p ∙ sym (pres1 (snd E))) ∙ retEq (fst e) (0 , tt))
        ∙ pres1 (snd Span.hom) }) (covers v)

      null : (v : fst low) → isInKer (C.L.A→B 20) (fst b v)
      null = ST.elim (λ _ → ST.isSetPathImplicit)
        (λ f → pointed (C.j ∘∙ (include ∘∙ f))
          T.∣ P.inl tt , funExt (λ z → sym (P.push (fst f z))) ∣₁)

      bottom : (v : π' 21 G) → isInKer (C.L.A→B 20) v
      bottom v = let i = invEq (fst e) v in cong (fst (C.L.A→B 20))
        (sym (all i ∙ secEq (fst e) v)) ∙ null (Span.map i)

      first-gap : isConnected 23 (typ C.Y)
      first-gap = higher C.Y 20 (isConnectedCofib 20 {f = fst include} c₁)
        (1π' 21 , λ y → T.rec (ST.squash₂ _ _) (λ { (v , t) → sym (bottom v) ∙ t })
          (post-surjective 20 C.j (inrConnected 22 (λ _ → tt) (fst include)
            (isConnected→isConnectedFun _ connected)) y))

  abstract
    second-gap : isConnected 24 (typ C.Y)
    second-gap = higher C.Y 21 first-gap (1π' 22 , λ y →
      T.rec (ST.squash₂ _ _) (λ { (v , t) → sym (pres1 (snd (C.L.A→B 21)))
      ∙ cong (fst (C.L.A→B 21)) (isContr→isProp gap _ v) ∙ t }) (A.lifts inj y))

    clearance : isConnected 25 (typ C.Y)
    clearance = higher C.Y 22 second-gap (1π' 23 , λ y →
      T.rec (ST.squash₂ _ _) (λ { (v , t) → sym (pres1 (snd (C.L.A→B 22)))
        ∙ cong (fst (C.L.A→B 22)) (isContr→isProp late _ v) ∙ t })
        (B.lifts (λ v _ → isContr→isProp gap-M v _) y))

  module Next = C.In 22 (17 , refl) using (lifts)

  abstract
    clearance₂ : isContr (π' 24 G) → isConnected 26 (typ C.Y)
    clearance₂ high = higher C.Y 23 clearance (1π' 24 , λ y →
      T.rec (ST.squash₂ _ _) (λ { (v , t) → sym (pres1 (snd (C.L.A→B 23)))
        ∙ cong (fst (C.L.A→B 23)) (isContr→isProp high _ v) ∙ t })
        (Next.lifts (λ v _ → isContr→isProp gap₂ v _) y))

  module Maps (n : ℕ) (c : isConnected (suc n) (typ C.Y))
    (Y : Pointed₀) (cY : isConnected 24 (typ Y)) (h : isOfHLevel (suc n) (typ Y)) where
    private
      extend : (f : G →∙ Y) → ((x : typ X) → fst f (fst include x) ≡ pt Y) → typ C.Y → typ Y
      extend f p (P.inl _) = pt Y
      extend f p (P.inr x) = fst f x
      extend f p (P.push z j) = p z (~ j)

    abstract
      vanishes : isContr (ST.∥ G →∙ Y ∥₂)
      vanishes = ∣ const∙ G Y ∣₂ , ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        sym (pointed f (T.map (λ p → pt Y , funExt (λ x →
          cong (Tr.rec h (extend f p)) (isContr→isProp c Tr.∣ P.inr x ∣ₕ Tr.∣ P.inl tt ∣ₕ)))
          (dimension (λ x → fst f (fst include x) ≡ pt Y) (λ _ → isConnectedPath 23 cY _ _))))
