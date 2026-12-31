{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module MooreJamesThird where

-- For the third sphere the suspension of the Hopf map extends
-- over M(S³,2), and any such extension is detected by H₃.
-- The result applies in every degree at once.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int using (pos; ·Comm; ·suc→0)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.Pi3S2 using (π₃S²≅ℤ)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom; bot□)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; IsGroupHom; isInjective)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; ℤ·≡·)
open import SuspendedEtaChain using (η₃; η₃-nonzero; four-three-square)
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import JamesTest using (James; Agreement)
open import UnstableClient using (quaternionic; six-three; first)
open import StemSeven.FourthStem using (q)
open import EtaSquareGroup using (five-three; five-three-at-one)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import MooreJamesHalf
import MooreCoextensionSuspension as Lift
import JamesFibreComparison as Fib
import JamesConnectivity as Conn
open S using (∣_∣₂)
open IsGroupHom

module Suspension (m : ℕ) where
  E = suspMapπ'Hom {A = S₊∙ 3} m
  private
    e = fst (quaternionic m)
    post = π'∘∙Hom (suc m) q
    module X = GroupStr (snd (π'Gr (suc m) (S₊∙ 4)))
    abstract
      right : (z : fst (π'Gr m (S₊∙ 3))) → fst e (1π' (suc (suc m)) , z) ≡ fst E z
      right z = cong (X._· fst E z) (pres1 (snd post)) ∙ X.·IdL _

  abstract
    injective : isInjective E
    injective z t = cong snd (sym (retEq e (1π' (suc (suc m)) , z)) ∙ cong (invEq e)
      (right z ∙ t ∙ sym (pres1 (snd E)) ∙ sym (right (1π' (suc m)))) ∙ retEq e (1π' (suc (suc m)) , 1π' (suc m)))

private
  module X = GroupStr (snd (π'Gr 3 (S₊∙ 3)))
  module E = M.Into V using (Extends; extend; image; low)
  e = fst five-three
  c = L.σ ∘∙ HopfMap
  abstract
    small : Choices
    small v = subst (λ u → (u ≡ 1π' 5) ⊎ (u ≡ ∣ η² ∣₂)) (secEq e v)
      (ℤ/2-elim {A = λ i → (fst e i ≡ 1π' 5) ⊎ (fst e i ≡ ∣ η² ∣₂)}
        (Sum.inl (pres1 (snd five-three))) (Sum.inr five-three-at-one) (invEq e v))

    period : pos 2 ℤ[ Test.G ]· ∣ η₃ ∣₂ ≡ 1π' 4
    period = cong (∣ η₃ ∣₂ X.·_) (X.·IdR ∣ η₃ ∣₂) ∙ four-three-square ∣ η₃ ∣₂

    test : T.∥ Test.Lift ∥₁
    test = Test.exists (Suspension.injective 3) period

    low : fst (A.up 2) ∣ c ∣₂ ≡ ∣ η₃ ∣₂
    low = cong ∣_∣₂ (sym (bot□ {A = S₊∙ 2} 2 HopfMap))

    two : pos 2 ℤ[ E.low ]· ∣ c ∣₂ ≡ 1π' 3
    two = sym (Iso.ret (fst (A.adj 2)) (pos 2 ℤ[ E.low ]· ∣ c ∣₂)) ∙ cong (fst (A.down 2))
      (homPresℤ· (A.up 2) ∣ c ∣₂ (pos 2) ∙ cong (pos 2 ℤ[ Test.G ]·_) low ∙ period)
      ∙ pres1 (snd (A.down 2))

    cuts : E.Extends ∣ c ∣₂
    cuts = E.extend ∣ c ∣₂ two

    null-test : (h : James) → NullTest h
    null-test h x r =
      let z , p = Chart.divide 11 D six-three 5 2 refl x
               (multiply D x 3 2 ∙ cong (pos 3 ℤ[ D ]·_) r ∙ rUnitℤ· D (pos 3))
      in cong (fst (L.H h 4)) (sym p) ∙ homPresℤ· (L.H h 4) z (pos 2)
        ∙ Chart.period 1 (π'Gr 5 (S₊∙ 5)) (first 2) (fst (L.H h 4) z)

    cancel : {V : Group₀} (e : GroupEquiv V ℤGroup) (z : fst V) →
      pos 2 ℤ[ V ]· z ≡ GroupStr.1g (snd V) → z ≡ GroupStr.1g (snd V)
    cancel {V} e z p = sym (retEq (fst e) z) ∙ cong (invEq (fst e)) (value ∙ sym (pres1 (snd f)))
      ∙ retEq (fst e) (GroupStr.1g (snd V))
      where
      f : GroupHom V ℤGroup
      f = GroupEquiv→GroupHom e
      value : fst f z ≡ pos 0
      value = ·suc→0 (fst f z) 1 (·Comm (fst f z) (pos 2) ∙ ℤ·≡· (pos 2) (fst f z)
        ∙ sym (homPresℤ· f z (pos 2)) ∙ cong (fst f) p ∙ pres1 (snd f))

module On (h : James) (a : Agreement h) where
  private
    module J = Fib.On h a using (module C; module G; bottom-null)

    module G = J.G
    module V₀ = M.Into J.C.F.fib using (low; obstruction)
    i = G.A→B 2
    con = Conn.On.connected h a

    abstract
      inject : isInjective i
      inject z r = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
          ∙ cong (fst (G.fib→A 2)) (isContr→isProp
            (connected-pi'-contractible {A = G.fib} 2 con) v (1π' 3))
          ∙ pres1 (snd (G.fib→A 2)) }) (G.Ker-A→B⊂Im-fib→A 2 z r)

      torsion : (v : fst V₀.low) → pos 2 ℤ[ V₀.low ]· v ≡ 1π' 3 → v ≡ 1π' 3
      torsion v r = T.rec (S.squash₂ _ _) (λ { (z , p) → sym p ∙ cong (fst i)
        (cancel π₃S²≅ℤ z (inject (pos 2 ℤ[ π'Gr 2 (S₊∙ 2) ]· z) (homPresℤ· i z (pos 2) ∙ cong (pos 2 ℤ[ V₀.low ]·_) p ∙ r)))
          ∙ pres1 (snd i) }) (G.Ker-B→fib⊂Im-A→B 1 v (isContr→isProp
            (connected-pi'-contractible {A = G.fib} 1 (isConnectedSubtr 4 1 con)) _ _))

    module Map (f : M.M →∙ V) (r : ∣ f ∘∙ M.bottom ∣₂ ≡ ∣ c ∣₂) where
      private
        abstract
          off : ∣ (h ∘∙ f) ∘∙ M.bottom ∣₂ ≡ 1π' 3
          off = cong ∣_∣₂ (∘∙-assoc h f M.bottom) ∙ cong (fst (π'∘∙Hom 2 h)) r
            ∙ cong ∣_∣₂ (sym (∘∙-assoc h L.σ HopfMap) ∙ cong (_∘∙ HopfMap) J.bottom-null
              ∙ →∙Homogeneous≡ (isHomogeneousPath _ _) refl)

          test-lift : h ∘∙ f ≡ const∙ _ _ → ∣ c ∣₂ ≡ 1π' 3
          test-lift p = sym r ∙ cong ∣_∣₂ match
            ∙ cong (fst (J.C.F.fib→A 2)) (torsion u (V₀.obstruction u T.∣ ∣ l ∣₂ , refl ∣₁))
            ∙ pres1 (snd (J.C.F.fib→A 2))
            where
            l : M.M →∙ J.C.F.fib
            l = Fib.FibreLift.lift h f p
            u : fst V₀.low
            u = ∣ l ∘∙ M.bottom ∣₂
            match : f ∘∙ M.bottom ≡ (fst , refl) ∘∙ (l ∘∙ M.bottom)
            match = →∙Homogeneous≡ (isHomogeneousPath _ _) refl

          live : ¬ (∣ h ∘∙ f ∣₂ ≡ ∣ const∙ _ _ ∣₂)
          live v = η₃-nonzero (sym low ∙ cong (fst (A.up 2))
            (T.rec (S.squash₂ _ _) test-lift (Iso.fun S.PathIdTrunc₀Iso v)) ∙ pres1 (snd (A.up 2)))

      module Halves = For h f (cong (pos 2 ℤ[ E.low ]·_) r ∙ two)
        (T₀.read (h ∘∙ f) off live) using (module Result)

      module Half = Halves.Result small (null-test h) test

  -- Read both invariants on a specified extension and coextension.
  module Evaluate (f : M.M →∙ V) (r : ∣ f ∘∙ M.bottom ∣₂ ≡ ∣ c ∣₂) = Map.Half f r

  module Degree (n : ℕ) where
    m = suc n
    G = π'Gr n (S₊∙ 3)
    Y = π'Gr (suc m) (S₊∙ 3)
    H = L.H h m
    E² = Cubical.Algebra.Group.MorphismProperties.compGroupHom (Suspension.E n)
      (suspMapπ'Hom {A = S₊∙ 4} m)
    second = π'∘∙Hom (suc m) η²
    Has : fst G → Type₀
    Has x = T.∥ Σ[ y ∈ fst Y ] (fst H y ≡ fst E² x) ×
      (pos 2 ℤ[ Y ]· y ≡ fst second (fst E² x)) ∥₁

    private
      module With (g : S₊∙ (suc n) →∙ S₊∙ 3) where
        module C = Lift.At n 2 2 g
        abstract
          owned : (f : M.M →∙ V) → ∣ f ∘∙ M.bottom ∣₂ ≡ ∣ c ∣₂ → C.Lift → Has ∣ g ∣₂
          owned f r (v , t) = T.∣ P.y , P.hopf , P.twice ∣₁
            where module P = Map.Half f r n g v t

          choose : (z : S.∥ M.M →∙ V ∥₂) → E.image z ≡ ∣ c ∣₂ → C.Lift → Has ∣ g ∣₂
          choose = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → isPropΠ λ _ → T.squash₁)) owned

          prove : pos 2 ℤ[ G ]· ∣ g ∣₂ ≡ 1π' m → Has ∣ g ∣₂
          prove p = T.rec2 T.squash₁ (λ { (z , a) → choose z a }) cuts
            (C.exists (Suspension.injective n) p)

    abstract
      exists : (x : fst G) → pos 2 ℤ[ G ]· x ≡ 1π' m → Has x
      exists = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) With.prove
