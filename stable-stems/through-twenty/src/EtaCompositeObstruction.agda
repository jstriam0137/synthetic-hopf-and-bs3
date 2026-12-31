{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EtaCompositeObstruction where

-- The cofiber of f η has the same bottom cell as C(f),
-- but the top connecting square now maps through Ση.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)

private module LoopAttachmentGap where
  -- For a cell attached along S^(2d−1) → S^d with d ≥ 7, the
  -- mod-two cohomology of the double loop space vanishes in
  -- degree 2d−1. Use the same James calculation one degree higher.
  open import Cubical.Foundations.Pointed.Fiber
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv)
  open import Cubical.Data.Unit using (Unit; tt)
  open import Cubical.Data.Nat using (ℕ; suc; _+_)
  open import Cubical.Data.Nat.Order using (<→≢)
  open import Cubical.Data.Sigma using (_×_; ΣPathP)
  open import Cubical.Foundations.GroupoidLaws using (lUnit)
  open import Cubical.HITs.Pushout.Base using (inr; push)
  open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
  open import Cubical.HITs.Susp using (Susp∙)
  open import Cubical.Homotopy.Loopspace using (Ω; Ω^→)
  open import Cubical.Homotopy.Connected
  open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
  open import HopfInvariantOne.Geometry.RelativeLoopShift using (loop-fiber-equivalence)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
  open import HopfInvariantOne.Geometry.CupSuspensionEquivalence using (cup-suspension-red-equivalence)
  open import HopfInvariantOne.Geometry.SuspendedSqWitness using (suspension-zero)
  import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
  import FiberGap
  open FiberGap.With ℤ/2

  suspend : (n : ℕ) (X : Pointed₀) → Reduced n X → Reduced (suc n) (Susp∙ (typ X))
  suspend n X g y = sym (secEq e y) ∙ cong (fst e) (g (invEq e y)) ∙ suspension-zero X n
    where e = cup-suspension-red-equivalence {A = X} n

  open import Cubical.Tactics.NatSolver using (solveℕ!)
  open import JamesLoopGap using (shift)
  import LoopSphereGap

  module At (a : ℕ) where
    d = 7 + a
    m = (3 + a) + (3 + a)
    z = 6 + m
    u = suc z

    module Attachment (w : S₊∙ u →∙ S₊∙ d) where
      module C = PointedArrow w using (Cofiber; quotient)
      private
        j = C.quotient
        high = isConnected→isConnectedFun (suc u) (sphereConnected u)
        module Ex = BlakersMassey□ (λ _ → tt) (fst w) u (6 + a) high
          (isConnectedFunCancel' (fst w) (λ _ → tt) d
            (isConnected→isConnectedFun (suc d) (sphereConnected d))
            (isConnected→isConnectedFun d (isConnectedSubtr d d
              (subst {x = suc u} (λ j → isConnected j (S₊ u)) solveℕ! (sphereConnected u)))))

        compare : Iso (Σ (Unit × S₊ d) Ex.PushoutPath×) (typ (fiber∙ j))
        Iso.fun compare ((tt , x) , p) = x , sym p
        Iso.inv compare (x , p) = (tt , x) , sym p
        Iso.sec compare _ = refl
        Iso.ret compare _ = refl

        rim : S₊∙ u →∙ fiber∙ j
        rim = Iso.fun compare ∘ Ex.toPullback ,
          cong (λ p → fst w (pt (S₊∙ u)) , p) (lUnit (sym (push (pt (S₊∙ u)))))
          ∙ ΣPathP (snd w , λ i → cong inr (λ k → snd w (i ∧ ~ k)) ∙ sym (push (pt (S₊∙ u))))

        f = Ω^→ 2 j

        abstract
          connected : isConnectedFun (u + (6 + a)) (fst rim)
          connected = isConnectedComp _ _ _ (isEquiv→isConnected _ (isoToIsEquiv compare) _)
            Ex.isConnected-toPullback

          small : Gap z (typ (fiber∙ f))
          small = by-map z (fst (fst e)) (isEquiv→isConnected _ (snd (fst e)) u)
            (by-map z (fst (Ω^→ 2 rim)) (isConnectedFun≤ u _ _ ((4 + a) , solveℕ!)
              (isConnectedΩ^→ ((6 + m) + (6 + a)) 2 rim connected))
              (shift (5 + m) 1 z ((4 + m) , solveℕ!)
                (shift (4 + m) 0 z ((3 + m) , solveℕ!)
                  (raw (S₊∙ (5 + m)) (Sphere.Initial.other-degree (4 + m) (5 + m)
                    (λ p → <→≢ (0 , refl) (sym p)))))))
            where
            e : Ω (Ω (fiber∙ j)) ≃∙ fiber∙ f
            e = loop-fiber-equivalence 2 j

          conn : isConnectedFun z (fst f)
          conn = isConnectedΩ^→ u 2 j (inrConnected (suc u) _ (fst w) high)

          base : isConnected 3 (typ (Ω (Ω C.Cofiber)))
          base = isConnectedFun→isConnected 3 (isConnectedFunCancel (fst f) (λ _ → tt) 2
            (isConnectedFun≤ 2 z _ ((4 + m) , solveℕ!) conn)
            (isConnected→isConnectedFun 3 (isConnectedSubtr 3 (3 + a)
              (subst {x = 6 + a} (λ j → isConnected j (typ (Ω (Ω (S₊∙ d))))) solveℕ!
                (isConnectedPath (6 + a) (isConnectedPath d (sphereConnected d) _ _) _ _)))))

      X = Ω (Ω C.Cofiber)
      abstract
        loops : Reduced u X
        loops = reduced X (Step.ascend f z 2 z refl base conn small
          (LoopSphereGap.At.loop 3 a 2 (1 , refl)))

        gap : Reduced (2 + u) (Susp∙ (typ (Susp∙ (typ X))))
        gap = suspend (suc u) (Susp∙ (typ X)) (suspend u X loops)

private module RelativeSquareObstruction where
  -- A lifting obstruction for maps detected by Sq². We use reduced
  -- cohomology and require only a gap three degrees above the input.
  -- No connectivity or upper dimension bound on X is needed.
  open import Cubical.Data.List.Base using ([]; _∷_)
  open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
  open import Cubical.Tactics.NatSolver using (solveℕ!)
  open import Cubical.Data.Nat.Order using (<→≢)
  open import Cubical.Data.Empty using (⊥; isProp⊥)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.AbGroup.Base using (AbGroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
  open import Cubical.Algebra.Group.MorphismProperties using (isInjective→isMono)
  open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙; coHomHom∙; 0ₕ∙)
  open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
  import HopfInvariantOne.Geometry.CofiberCohomologyConnecting as LES
  import HopfInvariantOne.Geometry.CofiberCohomologyExact as Exact
  import HopfInvariantOne.Geometry.CohomologyConnectingSquare as Square
  import HopfInvariantOne.Geometry.SphereInitialEMStage as Sphere
  import HopfInvariantOne.Geometry.InitialCoordinateParity as Parity
  open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
  import HopfInvariantOne.Geometry.DetectedSquareOnBottom as Detect
  open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺Hom)
  import HopfInvariantOne.Algebra.AdemWordCancellation as Check
  import HopfInvariantOne.SteenrodSource.TotalSquares as Total
  import HopfInvariantOne.SteenrodSource.TotalAdem as Adem
  import HopfInvariantOne.Geometry.TotalModTwoExponent as Exp
  import HopfInvariantOne.Geometry.ReducedSquaresIntoTotal as Reduced
  import FourCell
  open IsGroupHom using (pres1)
  open import SquareShift using (H; module Index)

  module At (n : ℕ) where
    module A₂ = Index n 2
    module B = Index (2 + n) 2 using (act; natural; reflects; value)

    -- Sq² Sq² = Sq³ Sq¹ = Sq¹ Sq² Sq¹, so only H^(n+3) is needed.
    abstract
      repeat-square : {X : Pointed₀} (x : H n X) → ((y : H (3 + n) X) → y ≡ 0ₕ∙ (3 + n)) →
        B.act (A₂.act x) ≡ 0ₕ∙ (4 + n)
      repeat-square {X} x p = E.faithful (4 + n) _ _
        (B.value (A₂.act x) ∙ cong (fst (U.Sq 2)) (A₂.value x) ∙ sym (A.+IdR _)
        ∙ cong (C.value (2 ∷ 2 ∷ []) A.+_) (sym tail-zero)
        ∙ C.cancels 4 ((2 ∷ 2 ∷ []) ∷ (1 ∷ 2 ∷ 1 ∷ []) ∷ []) refl
        ∙ sym (pres1 (E.embed (4 + n) .snd)))
        where
        module E = Reduced.At X
        module U = Total.Construction (typ X)
        module A = AbGroupStr (U.total .snd)
        module C = Check.At.With U.total (Adem.Construction.action (typ X))
          (Exp.At.double-zero (typ X)) (E.embed n .fst x)
        d : ℕ
        d = (n + 1) + 2
        gap : (u : H d X) → u ≡ 0ₕ∙ d
        gap = subst {x = 3 + n} {y = d} (λ j → (u : H j X) → u ≡ 0ₕ∙ j) solveℕ! p
        tail-zero : C.read ((1 ∷ 2 ∷ 1 ∷ []) ∷ []) ≡ A.0g
        tail-zero = A.+IdR _ ∙ sym (E.word-agrees n (1 ∷ 2 ∷ 1 ∷ []) x)
          ∙ cong (E.embed (d + 1) .fst) (cong (SqRed⁺ d 1) (gap _)
            ∙ pres1 (SqRed⁺Hom {A = X} d 1 .snd)) ∙ pres1 (E.embed (d + 1) .snd)

    module P = Parity.Sphere n using (module I; fundamental-nonzero)
    unit : H (2 + n) (S₊∙ (2 + n))
    unit = ST.∣ P.I.fundamental ∣₂

    module Along {X : Pointed₀} (q : X →∙ S₊∙ (2 + n))
      (x : H n X) (gap : (z : H (3 + n) X) → z ≡ 0ₕ∙ (3 + n))
      (second : A₂.act x ≡ coHomFun∙ (2 + n) q unit) where
      module Over {U : Pointed₀} (c : U →∙ S₊∙ (3 + n)) (v : U →∙ X) (a : S₊∙ (3 + n) →∙ S₊∙ (2 + n))
          (p : q ∘∙ v ≡ a ∘∙ c)
          (z₃₀ : (x : H n U) → x ≡ 0ₕ∙ n)
          (z₃₁ : (x : H (suc n) U) → x ≡ 0ₕ∙ (suc n))
          (z₃₂ : (x : H (2 + n) U) → x ≡ 0ₕ∙ (2 + n))
          (inj-c : isInjective (coHomHom∙ {G = ℤ/2} (3 + n) c)) where
        private
          module Q = Square.At v a c q (funExt⁻ (cong fst p)) using (module In; map)
          module V = PointedArrow v using (Cofiber; quotient)
          module A = PointedArrow a using (Cofiber; quotient)
          module L = LES.Sequence a ℤ/2 (3 + n) using (connecting; kernel-quotient-image-connecting)
          module M = LES.Sequence v ℤ/2 (3 + n)
          module D = Detect.At n (2 + n) 2 (1 , refl) (n , +-comm n 2) a using (detects)
          off = Sphere.Initial.other-degree
          mid = FourCell.At.restrict-inj v (suc n) z₃₁

          abstract
            extend : T.∥ Σ[ t ∈ H n V.Cofiber ] coHomFun∙ n V.quotient t ≡ x ∥₁
            extend = Exact.Exact.kernel-to-image v ℤ/2 n x (z₃₀ _)
            extend-unit : T.∥ Σ[ y ∈ H (2 + n) A.Cofiber ] coHomFun∙ (2 + n) A.quotient y ≡ unit ∥₁
            extend-unit = Exact.Exact.kernel-to-image a ℤ/2 (2 + n) unit (off (2 + n) (suc n) (λ r → <→≢ (0 , refl) r) _)

            kills : (y : H (2 + n) A.Cofiber) → coHomFun∙ (2 + n) A.quotient y ≡ unit →
              (t : H n V.Cofiber) → coHomFun∙ n V.quotient t ≡ x →
              coHomFun∙ (4 + n) Q.map (B.act y) ≡ 0ₕ∙ (4 + n)
            kills y hy t ht = B.natural Q.map y
              ∙ cong (B.act) equal ∙ repeat-square t (FourCell.At.gap v (2 + n) z₃₂ gap)
              where
              equal : coHomFun∙ (2 + n) Q.map y ≡ A₂.act t
              equal = isInjective→isMono (coHomHom∙ {G = ℤ/2} (2 + n) V.quotient) mid
                {coHomFun∙ (2 + n) Q.map y} {A₂.act t}
                (Exact.Functor.compose ℤ/2 (2 + n) V.quotient Q.map y
                  ∙ Exact.Functor.homotopy ℤ/2 (2 + n) (Q.map ∘∙ V.quotient) (A.quotient ∘∙ q) (λ _ → refl) y
                  ∙ sym (Exact.Functor.compose ℤ/2 (2 + n) q A.quotient y)
                  ∙ cong (coHomFun∙ (2 + n) q) hy ∙ sym second ∙ cong (A₂.act) (sym ht)
                  ∙ sym (A₂.natural V.quotient t))

        abstract
          impossible : Witness A.Cofiber (2 + n) 2 (n , +-comm n 2) → ⊥
          impossible w = T.rec2 isProp⊥ (λ { (t , ht) (y , hy) →
            D.detects w y (λ e → P.fundamental-nonzero (sym hy ∙ e))
              (B.reflects y (inj _ (kills y hy t ht))) }) extend extend-unit
            where
            inj : isInjective (coHomHom∙ {G = ℤ/2} (4 + n) Q.map)
            inj z null = T.rec (ST.squash₂ _ _) (λ { (b , eq) → sym eq ∙ cong (L.connecting .fst)
              (inj-c b (FourCell.At.connect-inj v (3 + n) gap (coHomFun∙ (3 + n) c b)
                (sym (Q.In.connecting-square ℤ/2 (3 + n) b)
                ∙ cong (coHomFun∙ (4 + n) Q.map) eq ∙ null))) ∙ pres1 (L.connecting .snd) })
              (L.kernel-quotient-image-connecting z (off (suc n) (3 + n) (λ r → <→≢ (1 , refl) (sym r)) _))

open import Cubical.Data.Empty using (⊥; isProp⊥)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.Data.Nat.Order using (<→≢; isProp≤)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Pushout using (cofib∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInjective)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
open import HopfInvariantOne.Geometry.SphereInitialEMStage using (module Initial)
open import HopfInvariantOne.Geometry.CofiberCounit using (connecting∙; connecting-natural∙; cofiber-map∙)
open import HopfInvariantOne.Geometry.CofiberCohomologyPuppe using (module SuspensionTerm)
open import SuspendedClasses using (normalize)
open import TenSquareEta using (module Hopf)
open import IteratedCounit using (Σ⁺; Ω⁺; ε; factor)
open import IteratedSquareTest using (from-thin; repeat)
open import TripleLoopSquare using (Detected)
open import ThinCohomology using (Thin)
open import SquareShift using (H)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)

import LoopAttachmentColumn

import IteratedConeObstruction
import FourCell
open IsGroupHom
open ST using (∣_∣₂)

module At (r : ℕ) where
  private module GapAt = LoopAttachmentGap.At r using (module Attachment; d; m; u; z)
  open GapAt using (d; m; z; u)
  private module R = RelativeSquareObstruction.At z using (module Along; module A₂; unit)

  a = Hopf.eta (5 + m)
  b = Hopf.eta z

  private
    abstract
      witness : Witness (cofib∙ (fst b)) (2 + z) 2 (z , +-comm z 2)
      witness = subst (Witness (cofib∙ (fst b)) (2 + z) 2) (isProp≤ _ _) (Hopf.witness z)

  module For (f : S₊∙ u →∙ S₊∙ d) where
    g = f ∘∙ a
    U = cofib∙ (fst g)
    C = cofib∙ (fst f)
    X = Σ⁺ 2 (Ω⁺ 2 C)
    c = connecting∙ (fst g)
    q = connecting∙ (fst f)
    q′ = q ∘∙ (ε 2 C)
    t : U →∙ C
    t = cofiber-map∙ (fst g) (fst f) (fst a) (λ x → x) (λ _ → refl)

    private
      module P = SuspensionTerm g ℤ/2 (3 + z)
        using (kernel-connecting-image-suspended; suspended-restriction)
      off = Initial.other-degree

      abstract
        square : q ∘∙ t ≡ b ∘∙ c
        square = connecting-natural∙ (fst g) (fst f) (fst a) (λ x → x) (λ _ → refl)
          ∙ cong (_∘∙ c) (normalize u a)

        inj : isInjective (coHomHom∙ {G = ℤ/2} (3 + z) c)
        inj x k = T.rec (ST.squash₂ _ _) (λ { (v , p) → sym p
          ∙ cong (fst P.suspended-restriction)
            (off d (2 + z) (λ e → <→≢ {n = (suc d)} {m = (3 + z)} ((6 + r) , solveℕ!) (sym e)) v)
          ∙ pres1 (snd P.suspended-restriction) }) (P.kernel-connecting-image-suspended x k)

        bottom-gap : (x : H z U) → x ≡ 0ₕ∙ z
        bottom-gap = FourCell.At.gap g (5 + m) (off u (4 + m) (<→≢ (2 , refl)))
          (off (6 + r) (5 + m) (λ e → <→≢ {n = d} {m = z} ((4 + r) , solveℕ!) (sym e)))

        middle-gap : (x : H u U) → x ≡ 0ₕ∙ u
        middle-gap = FourCell.At.gap g z (off u (5 + m) (<→≢ (1 , refl)))
          (off (6 + r) z (λ e → <→≢ {n = d} {m = u} ((5 + r) , solveℕ!) (sym e)))

        upper-gap : (x : H (2 + z) U) → x ≡ 0ₕ∙ (2 + z)
        upper-gap = FourCell.At.gap g u (off u z (<→≢ (0 , refl)))
          (off (6 + r) u (λ e → <→≢ {n = d} {m = (2 + z)} ((6 + r) , solveℕ!) (sym e)))

      Factors : Pointed₀ → Type₀
      Factors V = (u : V →∙ C) → Σ[ v ∈ (V →∙ X) ] (ε 2 C) ∘∙ v ≡ u

      splits : (V : Pointed₀) → Factors (Σ⁺ 2 V)
      splits V u = factor 2 {A = V} u

    Pullback = Σ[ x ∈ H z X ] R.A₂.act x ≡ coHomFun∙ (2 + z) q′ R.unit
    Gap = (y : H (3 + z) X) → y ≡ 0ₕ∙ (3 + z)

    abstract
      obstruction : Gap → Pullback → (V : Pointed₀) → U ≡ Σ⁺ 2 V → ⊥
      obstruction h (x , p) V k = kill (subst Factors (sym k) (splits V) t)
        where
        kill : (Σ[ v ∈ (U →∙ X) ] (ε 2 C) ∘∙ v ≡ t) → ⊥
        kill (v , r) = R.Along.Over.impossible q′ x h p c v b
          (∘∙-assoc q (ε 2 C) v ∙ cong (q ∘∙_) r ∙ square)
          bottom-gap middle-gap upper-gap inj witness

    module Given (detection : T.∥ Detected (4 + m) 2 (Ω⁺ 2 C) ∥₁) where
      private
        module L = GapAt.Attachment f using (X; gap)
        module D = LoopAttachmentColumn.At.Attachment 2 (suc r) f using (loops)
        abstract
          test : T.∥ Pullback ∥₁
          test = T.rec T.squash₁ (λ v → R.A₂.onto
            (repeat 2 (4 + m) 2 L.X (from-thin (4 + m) 2 L.X
              (subst {x = z} (λ j → Thin (0ₕ∙ j {G = ℤ/2} {A = L.X})) solveℕ! D.loops) v))
            (coHomFun∙ (2 + z) q′ R.unit)) detection

      abstract
        blocked : (h : S₊∙ z →∙ S₊∙ (5 + r)) →
          ∣ suspMap z (suspMap (5 + m) h) ∣₂ ≡ ∣ g ∣₂ → ⊥
        blocked h p = T.rec2 isProp⊥ (λ q h′ → obstruction L.gap h′ (cofib∙ (fst h))
          (sym (cong (λ u → cofib∙ (fst u)) q)
            ∙ IteratedConeObstruction.cone (5 + m) (4 + r) 2 h))
          (Iso.fun ST.PathIdTrunc₀Iso p) test
